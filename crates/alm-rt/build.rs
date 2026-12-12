use std::env;
use std::path::PathBuf;

fn build_async_core() {
    const SOURCES: [&str; 9] = [
        "sys_sync.c",
        "state_globals.c",
        "mailbox.c",
        "ring_stream.c",
        "mailbox_accessors.c",
        "alm_tenant.c",
        "alm_async.c",
        "str_pool.c",
        "bigint_pool.c",
    ];

    let manifest = PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let c_dir = manifest.join("async");
    let target_profile = {
        let out = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR is set by cargo"));
        let build_dir = out
            .ancestors()
            .find(|p| p.file_name().is_some_and(|n| n == "build"))
            .expect("OUT_DIR lives under target/<profile>/build/");
        build_dir
            .parent()
            .expect("build/ has a parent")
            .to_path_buf()
    };

    let cc = env::var("CC").unwrap_or_else(|_| "clang".into());
    let so = target_profile.join("libalm_async.so");
    let mut cmd = std::process::Command::new(&cc);
    cmd.arg("-shared")
        .arg("-fPIC")
        .arg("-O2")
        .arg("-std=gnu11")
        .arg("-Wall")
        .arg("-Wextra")
        .arg(format!("-I{}", c_dir.display()));
    for src in SOURCES {
        cmd.arg(c_dir.join(src));
        println!("cargo:rerun-if-changed=async/{src}");
    }
    println!("cargo:rerun-if-changed=async/alm_async.h");
    println!("cargo:rerun-if-changed=async/sys_sync.h");
    cmd.arg("-lpthread").arg("-o").arg(&so);
    let status = cmd
        .status()
        .unwrap_or_else(|e| panic!("failed to spawn {cc} for libalm_async.so: {e}"));
    if !status.success() {
        panic!("building libalm_async.so failed");
    }

    println!(
        "cargo:rustc-link-search=native={}",
        target_profile.display()
    );
    println!("cargo:rustc-link-lib=dylib=alm_async");
    println!(
        "cargo:rustc-link-arg=-Wl,-rpath,{}",
        target_profile.display()
    );
}

fn main() {
    println!(
        "cargo:rustc-env=ALM_PROFILE={}",
        env::var("PROFILE").unwrap_or_else(|_| "debug".into())
    );
    build_async_core();
}
