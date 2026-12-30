#!/usr/bin/env bash
# succinct-gpu-regress.sh LEAP OUT: `leap succinct prove --gpu`, with LEAP as for succinct-regress.sh, in the new directory OUT. The machine is
# this one, by an sshd of the test's own with a folder of OUT for the login's home, and vlean's command there is
# succinct-regress/machine-prove, which proves on the CPU. So it needs OpenSSH's server, and what succinct-regress.sh needs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
. "$here/succinct-regress/common.sh" "$1" "$2"

# The machine. What it is told to do is in `asked`. With a stage in `drop`, the connection ends in the middle of that, once.
machine=$out/machine; mkdir "$machine"; ssh=$out/ssh; mkdir "$ssh"
ssh-keygen -q -t ed25519 -N "" -f "$ssh/host"; ssh-keygen -q -t ed25519 -N "" -f "$ssh/key"
port=$(python3 -c 'import socket; s = socket.socket(); s.bind(("127.0.0.1", 0)); print(s.getsockname()[1])')
cat > "$ssh/shell" <<SH
#!/bin/bash
export HOME=$machine; cd "\$HOME"; script=\$SSH_ORIGINAL_COMMAND; echo "\$script" >> $out/asked
stage=\$(cat $out/drop 2> /dev/null)
lose() { rm $out/drop; kill \$PPID; exit; }
case "\$stage \$script" in
  "upload sh -c 'cat >"*) file=\${script##* }; head -c 100000 >> "\${file%\'}"; lose ;;
  "damage sh -c 'cat >"*) rm $out/drop; file=\${script##* }; bash -c "\$script"; printf x | dd of="\${file%\'}" bs=1 seek=1000 conv=notrunc status=none; exit ;;
  "prove sh -c 'exec vlean-gpu/prove vlean-gpu/"*) bash -c "\$script" & sleep 2; lose ;;
  "fetch sh -c 'tail -c"*) bash -c "\$script" | head -c 5000; sleep 1; lose ;;
esac
exec bash -c "\$script"
SH
chmod +x "$ssh/shell"
printf '%s\n' "Port $port" "ListenAddress 127.0.0.1" "HostKey $ssh/host" "AuthorizedKeysFile $ssh/key.pub" "PidFile $ssh/pid" "StrictModes no" "UsePAM no" "ForceCommand $ssh/shell" > "$ssh/server"
printf '%s\n' "Host box" "HostName 127.0.0.1" "Port $port" "IdentityFile $ssh/key" "IdentitiesOnly yes" "UserKnownHostsFile $ssh/known" "StrictHostKeyChecking accept-new" "LogLevel ERROR" \
  "Host nobody" "HostName 127.0.0.1" "Port 1" > "$ssh/client"
mkdir "$out/bin"; printf '#!/bin/bash\nexec /usr/bin/ssh -F %q "$@"\n' "$ssh/client" > "$out/bin/ssh"; chmod +x "$out/bin/ssh"; export PATH=$out/bin:$PATH
"$(command -v sshd || echo /usr/sbin/sshd)" -f "$ssh/server" -E "$ssh/log"
trap 'kill "$(cat "$ssh/pid")"' EXIT
problem() { has "$out/refused.json" "'$1' in r['error']['message']"; }
lost() { echo "$1" > "$out/drop"; refused gpu prove "${@:2}"; problem "the connection to box was lost"; [ ! -e "$out/drop" ] || fail "the connection was not lost at $1"; }
calls() { grep -c "$1" "$out/$2" || true; }

# What cannot work says so before anything is built.
for wrong in "--gpu -oProxyCommand=x" "--gpu box --gpu box"; do
  if "$leap" succinct prove --theorem goal $wrong -o no.vclaim 2> "$out/refused.log"; then fail "accepted: $wrong"; else [ $? = 2 ] || fail "the status of $wrong"; fi
done
if "$leap" succinct open --theorem goal --gpu box -o no.vclaim 2> /dev/null; then fail "open with a machine"; fi
refused gpu prove --theorem goal --gpu nobody -o no.vclaim; problem "cannot be reached"
refused gpu prove --theorem goal --gpu box -o no.vclaim; problem "ssh box \\'git clone"
mkdir "$machine/vlean-gpu"; cp "$here/succinct-regress/machine-prove" "$machine/vlean-gpu/prove"
# The prover starts systemd scopes, for which it can need any of this environment.
{ export -p; printf 'export %s=%q\n' TOOLS "$tools" CALLS "$out/proved" XDG_CACHE_HOME "$tools/cache"; } > "$machine/vlean-gpu/settings"
printf '{"k":"header","after":"%064d"}\n' 0 > "$machine/vlean-gpu/Mathlib.vlean"
refused gpu prove --theorem goal --gpu box -o no.vclaim; problem "another proof of Mathlib"; problem "git pull"
ln -sf "$tools/Mathlib.vlean" "$machine/vlean-gpu/Mathlib.vlean"
[ ! -e .lake/leap/set ] || fail "a machine that cannot prove was found after the build"

# A dry run says whether the machine is ready, and uploads nothing.
touch "$machine/vlean-gpu/broken"
prove --theorem goal --gpu box -o no.vclaim --dry-run
has "$out/report.json" "r['gpu']['host'] == 'box' and not r['gpu']['ready'] and 'no GPU found' in r['gpu']['problem'] and r['theorems']"
refused gpu prove --theorem goal --gpu box -o no.vclaim; problem "no GPU found"
rm "$machine/vlean-gpu/broken"
prove --theorem goal --gpu box -o no.vclaim --dry-run
has "$out/report.json" "r['gpu'] == {'host': 'box', 'ready': True, 'device': 'stand-in', 'problem': None}"
[ ! -e "$machine/vlean-gpu/jobs" ] || fail "a dry run left something on the machine"
echo "a machine that is not ready, and one that is: told"

# The connection is lost at each stage. The same command goes on: nothing is sent, proved or fetched twice.
job=(--theorem goal --gpu box -o proofs/goal.vclaim)
lost upload "${job[@]}"
echo damage > "$out/drop"; refused gpu prove "${job[@]}"; problem "was damaged on its way"
[ "$(calls "cat >>" asked)" = 1 ] || { cat "$out/asked" >&2; fail "the upload did not go on"; }
lost prove "${job[@]}"
sent=$(calls "cat >" asked)
lost fetch "${job[@]}"
[ "$(calls "cat >" asked)" = "$sent" ] || fail "something was sent twice"
prove "${job[@]}"
[ "$(calls prove proved)" = 1 ] || fail "something was proved twice"
grep -q "tail -c +5001 " "$out/asked" || { cat "$out/asked" >&2; fail "the download did not go on"; }
has "$out/report.json" "r['claim']['theorems'] == ['goal'] and 'gpu' not in r"
[ -z "$(ls "$machine/vlean-gpu/jobs")" ] || fail "a finished job is still on the machine"
apply; build
echo "a lost connection: went on"

# On top of the project's proofs, and of claims that it takes in.
prove --theorem Demo.double_even --gpu box -o proofs/even.vclaim
grep -q -- "--initial vlean-gpu/jobs/[0-9a-f-]*/from-[0-9a-f]* " "$out/asked" || { cat "$out/asked" >&2; fail "the proof to go on from"; }
apply; build
rm -rf .lake
prove --theorem use_double --gpu box -o proofs/use.vclaim
apply; build
echo "on top of proofs and claims: proved"

# Nothing that comes back is trusted. Here it is the proof of another job.
cp .lake/succinct/proofs/0002.vlean "$out/other.vlean"; mv "$machine/vlean-gpu/prove" "$machine/vlean-gpu/real"
cat > "$machine/vlean-gpu/prove" <<SH
#!/bin/bash
[ "\$1" != --ready ] || exec vlean-gpu/real "\$@"
while [ \$# -gt 0 ]; do [ "\$1" != -o ] || cp $out/other.vlean "\$2"; shift; done
SH
chmod +x "$machine/vlean-gpu/prove"
refused prover prove --theorem em_used --gpu box -o proofs/em.vclaim; problem "To have it proved again"
[ ! -e proofs/em.vclaim ] && [ ! -e .lake/succinct/proofs/0003.vlean ] || fail "a proof of something else was taken"
echo "a wrong proof: refused"

# Only the export and proofs went to the machine.
python3 - "$out/asked" <<'PY' || fail "something else was sent"
import re, sys
sent = [line for line in open(sys.argv[1]) if "'cat >" in line]
sys.exit(not sent or any(not re.fullmatch(r"sh -c 'cat >>? vlean-gpu/jobs/[0-9a-f]{12}-[0-9a-f]{12}/(export|from|base)-[0-9a-f]{16}\.part'\n", line) for line in sent))
PY
