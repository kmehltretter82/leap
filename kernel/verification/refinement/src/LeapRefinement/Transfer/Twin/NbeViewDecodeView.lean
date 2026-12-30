module

public import LeapRefinement.Transfer.Twin.NbeViewImpl

/-! Transfer of the packed-node view at the `nbe.View::view_node` closure. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors

namespace Leap.Host.Transfer

/-- The evaluator decodes the packed node against the extra arena of its own view. -/
theorem scope_backend.PackedNode.decode_view.i4014754759_src {own : Option InputId} {self : nbe.View}
    {p : scope_backend.PackedNode} {q rest : Cursor pureSignature} {r : scope_backend.NodeView}
    (hw : ArenaWF self.t.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.scope_backend.PackedNode.decode_view.i4014754759.LeapRefinement.Host.Twin.Bodies.L006_3
        p self).eval
      (Leap.Host.Twin.Body.Kernel.scope_backend.PackedNode.decode_view.i4014754759.LeapRefinement.Host.Twin.Bodies.L006_3
        p self).entry q = ok (r, rest)) :
    scope_backend.PackedNode.decode_view
      nbe.View.view_node.closure.Insts.CoreOpsFunctionFnTupleU32ArrayU322 p self = ok r :=
  scope_backend.PackedNode.decode_view.i4014754759_flat_src hw.base hq h

end Leap.Host.Transfer
