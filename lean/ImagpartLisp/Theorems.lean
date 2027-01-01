import ImagpartLisp.Theorems.Poly
import ImagpartLisp.Theorems.Tree
import ImagpartLisp.Theorems.Eval
import ImagpartLisp.Theorems.SelfEval
import ImagpartLisp.Theorems.Lambda
/-!
# 証明のまとめ

`#guard_msgs` は、下の出力が書いてあるとおりでなければビルドを失敗させる。
どの定理も Lean の標準の公理だけに依存し、`sorry`（証明の穴）を含まないことの確認になる。
-/
namespace ImagpartLisp

-- 読み方は一通り
/-- info: 'ImagpartLisp.coeff_toPoly_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms coeff_toPoly_inj

/-- info: 'ImagpartLisp.Poly.cons_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Poly.cons_inj

/-- info: 'ImagpartLisp.Poly.deg_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Poly.deg_cons

/-- info: 'ImagpartLisp.Poly.eval_cons_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Poly.eval_cons_eq

/-- info: 'ImagpartLisp.Poly.eval_car' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Poly.eval_car

/-- info: 'ImagpartLisp.Poly.eval_cdr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Poly.eval_cdr

/-- info: 'ImagpartLisp.exponent_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exponent_path

/-- info: 'ImagpartLisp.path_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms path_exponent

/-- info: 'ImagpartLisp.byPaths_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms byPaths_perm

/-- info: 'ImagpartLisp.Op.reassemble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Op.reassemble

/-- info: 'ImagpartLisp.ev_toPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ev_toPoly

/-- info: 'ImagpartLisp.Machine.Phi_toPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Machine.Phi_toPoly

/-- info: 'ImagpartLisp.Lam.beta_toPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lam.beta_toPoly

/-- info: 'ImagpartLisp.SelfEval.onLisp_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SelfEval.onLisp_correct

/-- info: 'ImagpartLisp.SelfEval.onLisp_correct_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SelfEval.onLisp_correct_poly


end ImagpartLisp
