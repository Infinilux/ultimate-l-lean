import ColumnRelativeGeneric
import UltimateL_WoodinGHConeOD
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate DigitFibre / digitFibre_m (D F i m B) in M :=
  ⟪∀ v, v ∈ B ↔ v ∈ D ∧ ∃ x, rd_entry0_sat_l(v,x,F) ∧ rd_entry0_sat_l(i,m,x)⟫

set_predicate NotDigit / notDigit_m (D F i m B) in M :=
  ⟪∀ v, v ∈ B ↔ v ∈ D ∧ ¬ ∃ x, rd_entry0_sat_l(v,x,F) ∧ rd_entry0_sat_l(i,m,x)⟫

set_predicate GoodDigit / goodDigit_m (D U F i m) in M :=
  ⟪∃ B ∈ U, DigitFibre(D,F,i,m,B)⟫

include Z in
theorem cc_real_digit_exists {w R D U F : M.Domain} (real : Baire_d J w R)
    (ult : Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (fn : M.IsSetFunctionFromTo J F D R) {i} (iw : M.mem i w) :
    ∃ m,M.mem m w ∧ GoodDigit D U F i m := by
  obtainₛ P,pw := ⟪𝒫(D)⟫
  apply Classical.byContradiction
  intro no
  obtainₛ (point) G,gf,read := ⟪m ∈ w ↦ B ∈ U | NotDigit(D,F,i,m,B)⟫ using J
  case value =>
    intro m mw
    obtainₛ C,cr := ⟪v ∈ D | ∃ x, rd_entry0_sat_l(v,x,F) ∧ rd_entry0_sat_l(i,m,x)⟫
    obtainₛ B,br := ⟪v ∈ D | ¬ ∃ x, rd_entry0_sat_l(v,x,F) ∧ rd_entry0_sat_l(i,m,x)⟫
    have bu : M.mem B U := (maximal_decides_d K pw ult (fun v h=>((cr v).mp h).1)
      (fun v=>(br v).trans (and_congr_right fun vd=>not_congr ((cr v).trans (and_iff_right vd)).symm))).resolve_left
      (fun cu=>no ⟨m,mw,C,cu,cr⟩)
    exact ⟨B,bu,br,fun V vr=>Z.1.eq_of_same_members B V (fun v=>(br v).trans (vr v).symm)⟩
  obtain ⟨v,vd,all⟩ := cc G (fn0_of_function_l K gf)
  obtain ⟨x,xr,vx⟩ := fn.2.2 v vd
  obtain ⟨m,mw,im⟩ := (fn0_of_function_l K ((real.2 x).mp xr)).2.1 i iw
  obtain ⟨B,bu,mb⟩ := gf.2.2 m mw
  exact (((read m B).mp mb).2 v |>.mp (all m B mw mb)).2 ⟨x,vx,im⟩

include Z in
theorem cc_real_digit_unique {w R D U F i m n : M.Domain} (real : Baire_d J w R)
    (ult : Maximal_d (ℳ:=M) D U) (fn : M.IsSetFunctionFromTo J F D R)
    (one : GoodDigit D U F i m) (two : GoodDigit D U F i n) :
    m=n := by
  obtain ⟨B,bu,br⟩ := one
  obtain ⟨C,cu,cr⟩ := two
  obtain ⟨L,lu,lb,lc⟩ := ult.1.2.2.2 B C bu cu
  obtain ⟨v,vL⟩ := ult.2.1 L lu
  obtain ⟨vd,x,vx,im⟩ := (br v).mp (lb v vL)
  obtain ⟨_,y,vy,in'⟩ := (cr v).mp (lc v vL)
  obtain rfl := fn.1.2 v x y vx vy
  have xr : M.mem x R := by
    obtain ⟨u,ur,vu⟩ := fn.2.2 v vd
    exact (fn.1.2 v x u vx vu).symm ▸ ur
  exact ((real.2 x).mp xr).1.2 i m n im in'

/-- A countably complete actual ultrafilter makes every Baire-valued
internal function constant on a measure-one set. No choice of representatives. -/
theorem cc_real_constant {w R D U F : M.Domain} (real : Baire_d J w R)
    (ult : Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (fn : M.IsSetFunctionFromTo J F D R) :
    ∃ r B,M.mem r R ∧ M.mem B U ∧ ∀ v,M.mem v B ↔ M.mem v D ∧ Rd_entry_d v r F := by
  obtainₛ (point) r,rf,rr := ⟪i ∈ w ↦ m ∈ w | GoodDigit(D,U,F,i,m)⟫ using J
  case value =>
    intro i iw
    obtain ⟨m,mw,good⟩ := cc_real_digit_exists Z real ult cc fn iw
    exact ⟨m,mw,good,fun n ng=>cc_real_digit_unique Z real ult fn good ng⟩
  have rR := (real.2 r).mpr rf
  obtainₛ B,br := ⟪v ∈ D | rd_entry0_sat_l(v,r,F)⟫
  refine ⟨r,B,rR,?_,br⟩
  obtainₛ P,pw := ⟪𝒫(D)⟫
  obtainₛ C,cr := ⟪v ∈ D | ¬ rd_entry0_sat_l(v,r,F)⟫
  rcases maximal_decides_d K pw ult (fun v h=>((br v).mp h).1)
    (fun v=>(cr v).trans (and_congr_right fun vd=>not_congr ((br v).trans (and_iff_right vd)).symm)) with good|bad
  · exact good
  · obtainₛ (point) G,gf,gr := ⟪i ∈ w ↦ H ∈ U | ∃ m ∈ w, rd_entry0_sat_l(i,m,r) ∧
      ∀ v, v ∈ H ↔ v ∈ C ∧ v ∈ D ∧ ∃ x, rd_entry0_sat_l(v,x,F) ∧ rd_entry0_sat_l(i,m,x)⟫ using J
    case value =>
      intro i iw
      obtain ⟨m,mw,im⟩ := rf.2.2 i iw
      obtain ⟨B',bu,read⟩ := (rr i m).mp im |>.2
      obtainₛ H,hr := ⟪v ∈ C | v ∈ B'⟫
      obtain ⟨K',ku,kc,kb⟩ := ult.1.2.2.2 C B' bad bu
      have hu := ult.1.2.2.1 K' H ku (fun v vk=>(hr v).mpr ⟨kc v vk,kb v vk⟩)
        (fun v vh=>((cr v).mp ((hr v).mp vh).1).1)
      have law v := (hr v).trans (and_congr_right fun _=> read v)
      refine ⟨H,hu,⟨m,mw,im,law⟩,?_⟩
      rintro K'' ⟨m',_,im',kl⟩
      obtain rfl := rf.1.2 i m m' im im'
      exact Z.1.eq_of_same_members H K'' fun v=>(law v).trans (kl v).symm
    obtain ⟨v,vd,all⟩ := cc G (fn0_of_function_l K gf)
    obtain ⟨a,ar,va⟩ := fn.2.2 v vd
    have same : r=a := by
      apply (fn0_of_function_l K rf).ext_l Z.1 (fn0_of_function_l K ((real.2 a).mp ar))
      intro i iw
      obtain ⟨H,hu,ih⟩ := gf.2.2 i iw
      obtain ⟨m',mw,im',read⟩ := (gr i H).mp ih |>.2
      obtain ⟨_,_,a',va',im''⟩ := (read v).mp (all i H iw ih)
      obtain rfl := fn.1.2 v a a' va va'
      exact ⟨m',im',im''⟩
    obtain ⟨i,_,iw⟩ := real.1.1.1
    obtain ⟨H,_,ih⟩ := gf.2.2 i iw
    obtain ⟨m,_,_,read⟩ := (gr i H).mp ih |>.2
    exact (((cr v).mp ((read v).mp (all i H iw ih)).1).2 (same.symm ▸ va)).elim
#print axioms cc_real_constant
end UltimateL.RouteCol
