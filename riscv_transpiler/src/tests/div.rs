use super::*;

#[test]
fn test_div() {
    test_reg_reg_op(&"div", 3, 20, 6);
    test_reg_reg_op(&"div", -3i32 as u32, -20i32 as u32, 6);
    test_reg_reg_op(&"div", -3i32 as u32, 20, -6i32 as u32);
    test_reg_reg_op(&"div", 3, -20i32 as u32, -6i32 as u32);
    test_reg_reg_op(&"div", (-1i32 as u32) << 31, (-1i32 as u32) << 31, 1);
    test_reg_reg_op(&"div", (-1i32 as u32) << 31, (-1i32 as u32) << 31, -1i32 as u32);
    test_reg_reg_op(&"div", -1i32 as u32, (-1i32 as u32) << 31, 0);
    test_reg_reg_op(&"div", -1i32 as u32, 1, 0);
    test_reg_reg_op(&"div", -1i32 as u32, 0, 0);
}
