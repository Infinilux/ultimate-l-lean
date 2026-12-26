import ColumnZhuFixedWitnessSource
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 3000000

/-- Rebuild the mixed parameter from the *whole* indicated real
universe and the actual high ordinal seed. This is one fixed formula;
no parameter supplied from a second selected witness is allowed. -/
set_predicate ZhuMixedBit / zhuMixedBit_m (S R s x f g u) in M using Z,Z.1,J :=
  ⟪∃ B,(∀ a,a∈B↔a∈R∨a=S)∧
    ∃ p,kpair_sat_l(p,B,s)∧ZhuWitnessBit(p,R,x,f,g,u)⟫

theorem zhu_mixed_bit_exact {S R B s p x f g q Y:M.Domain}
    (mix:∀ a,M.mem a B↔M.mem a R∨a=S)
    (pair:KPair_d M p B s) (sel:ZhuLeastWitness Z p R x f g q Y) :
    ∀u,ZhuMixedBit Z S R s x f g u↔ M.mem u Y :=by
  intro u
  have mx a : M.mem a B↔M.mem a R∨(∀ v,M.mem v a↔M.mem v S) := (mix a).trans (or_congr Iff.rfl ⟨fun e=>e ▸ fun _=>Iff.rfl,fun h=>Z.1.eq_of_same_members _ _ h⟩)
  refine ⟨?_,fun yes=>⟨B,mx,p,pair,(zhu_witness_bit_exact Z sel u).mpr yes⟩⟩
  rintro ⟨D,dm,t,tp,h⟩
  have eq : D=B :=Z.1.eq_of_same_members _ _ fun a=>(dm a).trans (mx a).symm
  subst D
  have ep:t=p:=kpair_unique_l M Z.1 tp pair
  subst t
  exact (zhu_witness_bit_exact Z sel u).mp h

/-- The selected least witness is read by a fixed ambient formula
relativized to the actual L(S,R) class. -/
noncomputable def zhuBitFormula : Formula 1 7 :=
  zhuMixedBit_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)

theorem zhuBitFormula_closed : zhuBitFormula.FreeClosed :=
  zhuMixedBit_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl

theorem zhuBitFormula_read (ρ:Env M 7) :
    Formula.satisfies ρ zhuBitFormula ↔
      ZhuMixedBit Z (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) := by
  simp only [zhuBitFormula,zhuMixedBit_sat_l Z]
  rfl

noncomputable def zhuRelativeBit_m : Formula 1 8 :=
  la_rel_m zhuBitFormula (.bound 0) (fun i=>.bound ⟨i.val+1,by omega⟩)

theorem zhuRelativeBit_closed : zhuRelativeBit_m.FreeClosed :=
  la_rel_closed_l zhuBitFormula zhuBitFormula_closed _ _ rfl (fun _=>rfl)

theorem zhu_relative_bit_read {T:M.Domain} (tr:M.TransitiveSet T)
    (η:Env (relativeModel Z T) 7) (ρ:Env M 8)
    (t:ρ.bound 0=T)
    (agree:∀ i:Fin 7,(η.bound i).val=ρ.bound ⟨i.val+1,by omega⟩) :
    Formula.satisfies ρ zhuRelativeBit_m ↔ Formula.satisfies η zhuBitFormula := by
  exact la_rel_sat_l (ZF.models_kpi_l Z) T tr zhuBitFormula zhuBitFormula_closed η ρ (.bound 0)
    (fun i=>.bound ⟨i.val+1,by omega⟩) t (fun i=>(agree i).symm)

#print axioms zhu_mixed_bit_exact
#print axioms zhu_relative_bit_read
end UltimateL.RouteCol
