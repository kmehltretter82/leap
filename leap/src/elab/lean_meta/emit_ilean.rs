//! Emit a stock `.ilean` v6 JSON file (`lean -i <iname>`) matching `Lean/Elab/Frontend.lean`:
//! runs `Lean.Server.findModuleRefs (localVars := false)`, `ModuleRefs.toLspModuleRefs`, and
//! `Lean.Json.compress (toJson (Ilean.mk ...))`.
#![forbid(unsafe_code)]
use super::{CommandInfo, Core, Elab, Meta, Trap, syntax};
use lean_rt::obj::Obj;
use lean_rt::typed::Value;
use lean_rt::views as lean;

pub(crate) fn emit_ilean<C: Core>(
    e: &mut Elab<C>,
    src: &str,
    explicit_imports: &[crate::build::plan::Import],
    infos: &[CommandInfo],
) -> Result<String, String> {
    let module = e.module;
    let mut meta = Meta::enter(e).ok_or("emitting .ilean requires the meta runtime")?;
    let rt = &mut meta.rt;
    let mut emit = || -> lean_rt::interp::R<String> {
        let file_map_fn = rt
            .find_str("Lean.FileMap.ofString")
            .ok_or_else(|| Trap("missing Lean.FileMap.ofString".into()))?;
        let file_map = rt.call_objs(file_map_fn, vec![Obj::string(src)])?;

        let mut all_trees: Vec<Obj<lean::InfoTree>> = Vec::new();
        for info in infos {
            let arr = info.complete();
            for t in arr.borrow().iter() {
                all_trees.push(t.to_owned());
            }
        }
        let trees = Obj::array_of(all_trees.into_iter()).erase();

        let find_refs = rt
            .find_str("Lean.Server.findModuleRefs")
            .ok_or_else(|| Trap("missing Lean.Server.findModuleRefs".into()))?;
        let mod_refs = rt.call_values(
            find_refs,
            vec![Value::Obj(file_map), Value::Obj(trees), Value::Scalar(0), Value::Scalar(0)],
        )?;

        let to_lsp = rt
            .find_str("Lean.Server.ModuleRefs.toLspModuleRefs")
            .ok_or_else(|| Trap("missing Lean.Server.ModuleRefs.toLspModuleRefs".into()))?;
        let pair = rt.call_objs(to_lsp, vec![mod_refs, Obj::scalar(0)])?;
        let lsp_refs = pair.borrow().field(0).to_owned();
        let decls = pair.borrow().field(1).to_owned();

        // `Lean.Lsp.ImportInfo`: 1 obj field (`module : String`), 3 scalar u8 fields (`isPrivate`, `isAll`, `isMeta`).
        let mut import_objs = Vec::with_capacity(explicit_imports.len());
        for imp in explicit_imports {
            let mut obj = Obj::ctor(0, [Obj::string(&imp.module)], 3);
            obj.set_scalar_field::<u8>(1, 0, u8::from(!imp.is_exported));
            obj.set_scalar_field::<u8>(1, 1, u8::from(imp.import_all));
            obj.set_scalar_field::<u8>(1, 2, u8::from(imp.is_meta));
            import_objs.push(obj);
        }
        let direct_imports = Obj::array(import_objs.into_iter());

        // `Lean.Server.Ilean`: `{ version := 6, module, directImports, references, decls }`.
        let mod_name = syntax::lean_name_owned(&mut rt.host, module).erase();
        let ilean = Obj::ctor(0, [Obj::scalar(6), mod_name, direct_imports, lsp_refs, decls], 0);

        let to_json_inst = rt
            .find_str("Lean.Server.instToJsonIlean")
            .ok_or_else(|| Trap("missing Lean.Server.instToJsonIlean".into()))?;
        let to_json_fn = rt.call_objs(to_json_inst, Vec::new())?;
        let json: Obj = rt.apply_obj(to_json_fn, [ilean])?;

        let compress = rt
            .find_str("Lean.Json.compress")
            .ok_or_else(|| Trap("missing Lean.Json.compress".into()))?;
        let out = rt.call_objs(compress, vec![json])?;
        Ok(out.borrow().str().to_owned())
    };
    emit().map_err(|Trap(message)| message)
}
