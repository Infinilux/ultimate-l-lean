import ColumnFactorBaireValue
import ColumnZhuFactorConstOrdinalImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE

include ZE in
theorem zhu_factor_baire_value (e : FullMap M E) {w R S V F X P L o wf g D p : M.Domain}
    {H Q h B b : E.Domain}
    (real : Baire_d J w R) (ord : ∀ a,M.mem a S → M.IsOrdinal a)
    (pc : ZhuBodyLaw R P (fun p=>E.mem (e.map p) H))
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (secs : RelSectionSet R F V X)
    (car : ∀ x Y,Rd_entry_d x Y F → BoundFactorCarrier (M:=M) S x V Y)
    (trans : ∀ x Y,Rd_entry_d x Y F → M.TransitiveSet Y)
    (ffam : ∀ x,M.mem x R → ∃ Y,Rd_entry_d x Y F ∧ M.mem o Y)
    (read : FactorCollapseRead e X H Q h B)
    (wv : FactorValue e Q h wf (e.map w)) (wc : FactorConst (M:=M) R w wf)
    (df : M.IsSetFunctionFromTo J D w X)
    (dc : ∀n f,Rd_entry_d n f D → FactorConst (M:=M) R n f)
    (dv : ∀ n f,Rd_entry_d n f D → FactorValue e Q h f (e.map n))
    (gv : FactorValue e Q h g b)
    (pg : E.mem (e.map p) H) (br : ∀x y,M.mem x p → Rd_entry_d x y g → M.mem y R) :
    Fn0_d (e.map w) (e.map w) b ∧
      ∀ n v,M.mem n w → M.mem v w →
        (Rd_entry_d (e.map n) (e.map v) b ↔ GroundLarge (fun q=>E.mem (e.map q) H)
          (fun x=>∃ y,Rd_entry_d x y g ∧ Rd_entry_d n v y)) := by
  have sub q (qg : E.mem (e.map q) H) := (pc.sub q (gen.proper q qg).1)
  let φ : Formula 1 3 := fn0_m (.bound 0) (.bound 1) (.bound 2)
  have cl : φ.FreeClosed := by decide
  have f := zhu_factor_los_native3 Z ZE e real ord pc order gen secs car trans ffam read wv wv gv
    (φ:=φ) (fn0_delta_l ..) cl (A:=fun a b c=>Fn0_d a b c) (C:=fun a b c=>Fn0_d a b c)
    (fun ρ=>fn0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2))
    (fun ρ=>fn0_sat_l ZE.1 ρ (.bound 0) (.bound 1) (.bound 2))
  refine ⟨f.mp ⟨p,pg,fun x xp=>by
    have xr := sub p pg x xp
    obtain ⟨y,yV,xy⟩ := ((secs g).mp (read.bounds g b gv).1).1.2.1 x xr
    exact ⟨w,w,y,(factor_const_read Z wc x w).mpr ⟨xr,rfl⟩,
      (factor_const_read Z wc x w).mpr ⟨xr,rfl⟩,xy,fn0_of_function_l K ((real.2 y).mp (br x y xp xy))⟩⟩,?_⟩
  intro n v nw vw
  obtain ⟨a,aX,na⟩ := df.2.2 n nw
  obtain ⟨c,cX,vc⟩ := df.2.2 v vw
  let ψ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  have pcl : ψ.FreeClosed := by decide
  have digits := zhu_factor_los_native3 Z ZE e real ord pc order gen secs car trans ffam read
    (dv n a na) (dv v c vc) gv (φ:=ψ) (rd_entry0_delta_l ..) pcl
    (A:=fun a b c=>Rd_entry_d a b c) (C:=fun a b c=>Rd_entry_d a b c)
    (fun ρ=>rd_entry0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2))
    (fun ρ=>rd_entry0_sat_l ZE.1 ρ (.bound 0) (.bound 1) (.bound 2))
  refine digits.symm.trans (large_truth_congr sub ?_)
  intro x xr
  constructor
  · rintro ⟨n',v',y,xn,xv,xy,dg⟩
    have nn := ((factor_const_read Z (dc n a na) x n').mp xn).2
    have vv := ((factor_const_read Z (dc v c vc) x v').mp xv).2
    exact ⟨y,xy,nn ▸ vv ▸ dg⟩
  · rintro ⟨y,xy,dg⟩
    exact ⟨n,v,y,(factor_const_read Z (dc n a na) x n).mpr ⟨xr,rfl⟩,
      (factor_const_read Z (dc v c vc) x v).mpr ⟨xr,rfl⟩,xy,dg⟩

#print axioms zhu_factor_baire_value
end UltimateL.RouteCol
