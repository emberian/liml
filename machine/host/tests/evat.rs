//! The REPL image's one foreign function (`fficustom`, deep/living/eval) dispatching to the
//! multi-vat link: the calls a vat makes, through the entry the linked binary would use.

#[test]
fn custom_is_the_board_link() {
    let dir = std::env::temp_dir().join(format!("g3-evat-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("spool")).unwrap();
    std::fs::write(dir.join("spool/255.0"), [7u8, 1, 2, 3]).unwrap(); // from the world, to vat 7
    std::env::set_var("VAT_ID", "7");
    std::env::set_var("VAT_DIR", &dir);
    let call = |op: u8, c: &[u8], a: &mut [u8]| {
        let mut arg = vec![op];
        arg.extend_from_slice(c);
        unsafe { g3_host::evat_custom(arg.as_ptr(), arg.len(), a.as_mut_ptr(), a.len()) }
    };
    let mut a = [9u8; 64];
    call(1, &[], &mut a); // jget: the journal is empty
    assert_eq!(a[0], 0);
    call(2, &[], &mut a); // recv
    assert_eq!(a[..7], [0, 255, 0, 0, 1, 2, 3]);
    a[0] = 1;
    let rec = a;
    call(3, &rec, &mut []); // jput
    call(4, &[254, 42], &mut []); // emit
    assert_eq!(std::fs::read(dir.join("j.7")).unwrap(), rec);
    assert_eq!(std::fs::read(dir.join("spool/7.0")).unwrap(), [254, 42]);
    let _ = std::fs::remove_dir_all(&dir);
}
