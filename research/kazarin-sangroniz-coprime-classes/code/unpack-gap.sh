#!/bin/sh
# Optional workspace-local replay runtime for Ubuntu amd64.
set -eu
cd "$(dirname "$0")/.."
mkdir -p .scratch/deb .scratch/gap
while read -r path sha; do
    file=".scratch/deb/${path##*/}"
    if [ ! -f "$file" ]; then
        curl -fsSL --max-time 60 "https://archive.ubuntu.com/ubuntu/$path" -o "$file"
    fi
    printf '%s  %s\n' "$sha" "$file" | sha256sum -c -
    nice -n 10 dpkg-deb -x "$file" .scratch/gap
done < data/gap-ubuntu-amd64.txt
cat > .scratch/gap-local <<'GAPSH'
#!/bin/sh
root=$(CDPATH= cd -- "$(dirname -- "$0")/gap/usr" && pwd)
lib="$root/lib/x86_64-linux-gnu"
export LD_LIBRARY_PATH="$lib"
exec "$lib/gap/gap" -r -l "$root/share/gap" "$@"
GAPSH
chmod +x .scratch/gap-local
