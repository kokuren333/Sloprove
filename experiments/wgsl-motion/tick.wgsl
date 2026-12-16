// One independent tick per row. Host preflights the exact static bindings,
// config and dispatch count before submission; see README.md.
struct Params {
    n: u32,
    lo: i32,
    hi: i32,
    k: i32,
}

@group(0) @binding(0) var<storage, read> src: array<vec4<i32>>;
@group(0) @binding(1) var<storage, read_write> dst: array<vec4<i32>>;
@group(0) @binding(2) var<uniform> p: Params;

@compute @workgroup_size(64, 1, 1)
fn tick(@builtin(global_invocation_id) gid: vec3<u32>) {
    // Uniform no-write fallback, not a replacement for host error reporting.
    if (p.n > arrayLength(&src) || p.n > arrayLength(&dst)) {
        return;
    }
    let i = gid.x;
    if (i >= p.n) {
        return;
    }

    let row = src[i];
    if (row.x < p.lo || row.x > p.hi ||
        row.y < 0 || row.y > 1 || row.z < 0 || row.z > 1 || row.w != 0) {
        dst[i] = vec4<i32>(0, 0, 0, 0);
        return;
    }

    let moved = row.x + p.k * (row.z - row.y);
    dst[i] = vec4<i32>(1, clamp(moved, p.lo, p.hi), 0, 0);
}
