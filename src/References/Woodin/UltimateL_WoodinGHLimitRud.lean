import UltimateL_WoodinRemark44DownwardJensen
import YesMetaZFC.SetTheory.InnerModel.Separation.Bounded

/-! Seed-independent certification for selected limit-level witnesses.
The readiness statement is a single first-order sentence. The
comparison reconstructs all earlier levels of the competing seed inside
the actual carrier, rather than equating arbitrary same-degree levels. -/
namespace UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- Two earlier layers at the same limit have a common earlier
upper layer, by ordinal trichotomy and monotonicity of the true Ja. -/
private theorem limit_pair_enclosure {β S a b X Y : M.Domain}
    (lim : M.IsLimitOrdinal β) (aβ : M.mem a β) (bβ : M.mem b β)
    (hX : Relative.Ja_value_d S a X) (hY : Relative.Ja_value_d S b Y) :
    ∃ c U, M.mem c β ∧ Relative.Ja_value_d S c U ∧
      M.MemberSubset X U ∧ M.MemberSubset Y U := by
  let K := ZF.models_kpi_l Z
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (lim.1.mem aβ) (lim.1.mem bβ) with h | h | h
  · subst b
    have eq := ja_value_unique_l S K hX hY
    exact ⟨a,X,aβ,hX,(fun _ => id),fun y h => eq.symm ▸ h⟩
  · exact ⟨b,Y,bβ,hY,ja_mono_l S K (fun u hu => (lim.1.mem bβ).transitive a h u hu) hX hY,(fun _ => id)⟩
  · exact ⟨a,X,aβ,hX,(fun _ => id),ja_mono_l S K (fun u hu => (lim.1.mem aβ).transitive b h u hu) hY hX⟩

/-- A nonzero limit in the plain transitive-seed hierarchy is
rudimentarily closed. This is the plain Relative.Ja construction,
not the predicate hierarchy with a similarly named closure theorem. -/
theorem plain_jensen_limit_rud {β S B : M.Domain}
    (lim : M.IsLimitOrdinal β) (lev : Ja_d (M := M) S β B) : Rd_closed_d B := by
  let K := ZF.models_kpi_l Z
  intro op x y z xB yB zB a ha
  obtain ⟨i,iβ,I0,hI,xI⟩ := (ja_limit_l S K lim lev.2 x).mp xB
  obtain ⟨j,jβ,J0,hJ,yJ⟩ := (ja_limit_l S K lim lev.2 y).mp yB
  obtain ⟨k,kβ,K0,hK,zK⟩ := (ja_limit_l S K lim lev.2 z).mp zB
  obtain ⟨l,L0,lβ,hL,IL,JL⟩ := limit_pair_enclosure Z lim iβ jβ hI hJ
  obtain ⟨d,D,dβ,hD,LD,KD⟩ := limit_pair_enclosure Z lim lβ kβ hL hK
  obtain ⟨E,hE⟩ := jh_step_exists_l K D
  have L := jh_step_spec_l K hE
  have ae := L.1 op x y z (L.2.1 x (LD x (IL x xI))) (L.2.1 y (LD y (JL y yJ)))
    (L.2.1 z (KD z zK)) a ha
  exact (ja_equation_l S K lev.2 a).mpr (.inr ⟨d,dβ,D,hD,E,hE,ae⟩)

/-- Actual Δ₀ separation in the plain relative Jensen limit. The
transitive parameter bound comes from earlier genuine levels. -/
theorem plain_jensen_limit_separation {β S B X : M.Domain} {n : Nat}
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (lev : Ja_d (M := M) S β B)
    (xB : M.mem X B) (φ : Delta0UnarySchema n) (ρ : Env M n)
    (params : ∀ i, M.mem (ρ.bound i) B) :
    ∃ Y, M.mem Y B ∧ ∀ x, M.mem x Y ↔ M.mem x X ∧ φ.toUnarySchema.denote ρ x := by
  let K := ZF.models_kpi_l Z
  let k := ZF.modelsKP Z
  have rud := plain_jensen_limit_rud Z lim lev
  have enclosure (y) (yB : M.mem y B) : ∃ U, M.mem U B ∧ M.TransitiveSet U ∧ M.mem y U := by
    obtain ⟨a,aβ,U,levU,yU⟩ := (ja_limit_l S K lim lev.2 y).mp yB
    exact ⟨U,ja_mem_l S K aβ levU lev.2,ja_transitive_l S K trS levU,yU⟩
  obtain ⟨U,uB,trU,xU⟩ := enclosure X xB
  obtain ⟨V,vB,trV,uv,all⟩ := rd_finite_enclosed_l k rud uB trU (List.ofFn ρ.bound) (by
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact enclosure (ρ.bound i) (params i))
  exact rd_separation_l k rud (ja_transitive_l S K trS lev.2) vB trV φ ρ
    (fun i => all _ (List.mem_ofFn.mpr ⟨i,rfl⟩)) (uv X xU)

end UltimateL.Intro.Remark44.Bounded

