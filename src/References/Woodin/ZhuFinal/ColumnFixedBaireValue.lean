import ColumnFixedOmegaAlign
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP Z

theorem fixed_baire_value {w R D V X H Q h B o z wf g L b : M.Domain}
    (real : Baire_d J w R)
    (ultra : Maximal_d (ℳ:=M) D H)
    (space : M.IsFunctionSpace J X D V)
    (trans : M.TransitiveSet V) (ov : M.mem o V) (od : ∀y,M.mem y V→Ob_d z y)
    (read : FactorCollapseRead (factorId M) X H Q h B)
    (wv : FactorValue (factorId M) Q h wf w) (wc : FactorConst (M:=M) D w wf)
    (df : M.IsSetFunctionFromTo J L w X)
    (dc : ∀n f,Rd_entry_d n f L → FactorConst (M:=M) D n f)
    (dv : ∀ n f,Rd_entry_d n f L → FactorValue (factorId M) Q h f n)
    (gv : FactorValue (factorId M) Q h g b)
    : (Fn0_d w w b ↔ GroundLarge (fun p=>M.mem p H) (fun x=>∃ y,Rd_entry_d x y g ∧ M.mem y R)) ∧
      ∀ n v,M.mem n w → M.mem v w →
        (Rd_entry_d n v b ↔ GroundLarge (fun q=>M.mem q H)
          (fun x=>∃ y,Rd_entry_d x y g ∧ Rd_entry_d n v y)) := by
  have sub q (qg : M.mem q H) := ultra.1.1 q qg
  let φ : Formula 1 3 := fn0_m (.bound 0) (.bound 1) (.bound 2)
  have cl : φ.FreeClosed := by decide
  have f := fixed_los_native3 Z ultra space trans ov od read wv wv gv
    (φ:=φ) (fn0_delta_l ..) cl (A:=fun a b c=>Fn0_d a b c) (C:=fun a b c=>Fn0_d a b c)
    (fun ρ=>fn0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2))
    (fun ρ=>fn0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2))
  refine ⟨f.symm.trans (large_truth_congr sub (fun x xd=>?_)),?_⟩
  · constructor
    · rintro ⟨u,v,y,xu,xv,xy,yf⟩
      have eq₁ := ((factor_const_read Z wc x u).mp xu).2
      have eq₂ := ((factor_const_read Z wc x v).mp xv).2
      subst u; subst v
      exact ⟨y,xy,(real.2 y).mpr (fn0_function_l K yf)⟩
    · rintro ⟨y,xy,yr⟩
      exact ⟨w,w,y,(factor_const_read Z wc x w).mpr ⟨xd,rfl⟩,(factor_const_read Z wc x w).mpr ⟨xd,rfl⟩,
        xy,fn0_of_function_l K ((real.2 y).mp yr)⟩
  intro n v nw vw
  obtain ⟨a,aX,na⟩ := df.2.2 n nw
  obtain ⟨c,cX,vc⟩ := df.2.2 v vw
  let ψ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  have pcl : ψ.FreeClosed := by decide
  have digits := fixed_los_native3 Z ultra space trans ov od read
    (dv n a na) (dv v c vc) gv (φ:=ψ) (rd_entry0_delta_l ..) pcl
    (A:=fun a b c=>Rd_entry_d a b c) (C:=fun a b c=>Rd_entry_d a b c)
    (fun ρ=>rd_entry0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2))
    (fun ρ=>rd_entry0_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2))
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

#print axioms fixed_baire_value
end UltimateL.RouteCol
