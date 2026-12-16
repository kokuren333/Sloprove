set -eu
P=$(lean --print-prefix)
for m in Prelude Data/List/Basic Data/Int/Basic GetElem; do
 lean -R "$P/src/lean" -c "${m//\//_}.c" "$P/src/lean/Init/$m.lean"
done
