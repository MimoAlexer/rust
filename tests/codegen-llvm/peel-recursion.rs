//@ min-llvm-version: 23
//@ revisions: normal peel never
//@ compile-flags: -O -Ccodegen-units=1 -Csymbol-mangling-version=v0 -Zverify-llvm-ir
//@[peel] compile-flags: -Cllvm-args=-rust-peel-recursion
//@[never] compile-flags: -Cllvm-args=-rust-peel-recursion

#![crate_type = "lib"]

// CHECK-LABEL: define internal {{.*}}@{{.*}}4walk(
// normal-COUNT-2: call {{.*}}4walk(
// peel-COUNT-4: call {{.*}}4walk(
// never-COUNT-2: call {{.*}}4walk(
// CHECK-NOT: call {{.*}}4walk(
#[cfg_attr(never, inline(never))]
fn walk(data: &[u32], n: u32) -> u64 {
    if n == 0 {
        return 1;
    }
    let left = data[n as usize];
    let a = walk(data, left);
    let b = walk(data, n - left);
    a * b + 1
}

// CHECK-LABEL: @root(
#[no_mangle]
pub fn root(data: &[u32], n: u32) -> u64 {
    walk(data, n)
}

// CHECK-LABEL: define internal {{.*}}@{{.*}}6append(
// normal-COUNT-2: call {{.*}}6append(
// peel: switch i32
// peel: i32 3, label
// peel-COUNT-2: call {{.*}}6append(
// never-COUNT-2: call {{.*}}6append(
// CHECK-NOT: call {{.*}}6append(
#[cfg_attr(never, inline(never))]
fn append(state: &mut u32, depth: u32) -> u32 {
    if depth == 0 {
        *state += 1;
        return *state;
    }
    let left = append(state, depth - 1);
    let right = append(state, depth - 1);
    *state = left ^ right;
    left + right
}

// CHECK-LABEL: @write_root(
#[no_mangle]
pub fn write_root(state: &mut u32, depth: u32) -> u32 {
    append(state, depth)
}

// A different argument on each edge keeps the generic guarded expansion.
// CHECK-LABEL: define internal {{.*}}@{{.*}}6branch(
// normal-COUNT-2: call {{.*}}6branch(
// peel-COUNT-3: icmp eq i32
// peel-COUNT-4: call {{.*}}6branch(
// never-COUNT-2: call {{.*}}6branch(
// CHECK-NOT: call {{.*}}6branch(
#[cfg_attr(never, inline(never))]
fn branch(state: &mut u32, depth: u32, seed: u32) -> u32 {
    if depth == 0 {
        *state += seed;
        return *state;
    }
    let left = branch(state, depth - 1, seed + 1);
    let right = branch(state, depth - 1, seed + 2);
    *state = left ^ right;
    left + right
}

// CHECK-LABEL: @branch_root(
#[no_mangle]
pub fn branch_root(state: &mut u32, depth: u32, seed: u32) -> u32 {
    branch(state, depth, seed)
}
