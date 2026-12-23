import UltimateL_WoodinGHStepLeg

/-! A source injection into a pointwise fixed set precludes any new
elements in the image of its domain. This comparison concerns the graph in
the source, even if the entire source is countable from outside. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

variable {e₁ : M.Domain}

include hw map tt in
theorem gh_step_injection (pp : Rd_entry_d p p' f) (aa : Rd_entry_d A A f)
    (ee : Rd_entry_d e e₁ f) (inj : M.IsSetInjectionFromTo J e p A) :
    M.IsSetInjectionFromTo J e₁ p' A := by
  obtain ⟨d,R,d',R',mc,mt,emb⟩ := map.2.2.2.2
  let η (p e : M.Domain) : Env M 3 := ⟨fun i => [p,A,e].get i,fun _ => A⟩
  let ψ : Formula 1 3 := co_inj0_m .newest (.bound 1) (.bound 2)
  have read p e : Formula.satisfies (η p e) ψ ↔ M.IsSetInjectionFromTo J e p A :=
    (co_inj0_sat_l Z.1 (η p e) .newest (.bound 1) (.bound 2)).trans (co_inj0_iff_l K)
  have law := smap_delta_l J Z hw map.1 tt mc mt emb ψ
    (co_inj0_m_freeClosed _ _ _ rfl rfl rfl) (co_inj0_delta_l ..) (η p e) (η p' e₁)
    (Fin.cases pp (Fin.cases aa (Fin.cases ee (fun i => i.elim0))))
  exact (read _ _).mp (law.mp ((read _ _).mpr inj))

include hw map tt in
theorem gh_step_range (pp : Rd_entry_d p p' f) (ii : Rd_entry_d i i f)
    (ee : Rd_entry_d e e₁ f) :
    (∃ z, M.mem z p ∧ Rd_entry_d z i e) ↔ ∃ z, M.mem z p' ∧ Rd_entry_d z i e₁ := by
  obtain ⟨d,R,d',R',mc,mt,emb⟩ := map.2.2.2.2
  let η (p e : M.Domain) : Env M 3 := ⟨fun j => [p,i,e].get j,fun _ => i⟩
  let ψ : Formula 1 3 := .existsMem .newest (rd_entry0_m .newest (.bound 2) (.bound 3))
  have read p e : Formula.satisfies (η p e) ψ ↔ ∃ z, M.mem z p ∧ Rd_entry_d z i e := by
    simp only [ψ,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  have law := smap_delta_l J Z hw map.1 tt mc mt emb ψ
    (by simp -implicitDefEqProofs [ψ]) (.existsMem _ (rd_entry0_delta_l ..)) (η p e) (η p' e₁)
    (Fin.cases pp (Fin.cases ii (Fin.cases ee (fun j => j.elim0))))
  exact (read _ _).symm.trans (law.trans (read _ _))

include hw map tt in
theorem gh_step_onto (pp : Rd_entry_d p p' f) (aa : Rd_entry_d A A f)
    (fixed : ∀ i, M.mem i A → Rd_entry_d i i f)
    (ec : M.mem e C) (inj : M.IsSetInjectionFromTo J e p A) :
    ∀ t, M.mem t p' → ∃ z, M.mem z p ∧ Rd_entry_d z t f := by
  obtain ⟨d,R,d',R',mc,mt,emb⟩ := map.2.2.2.2
  obtain ⟨e₁,_,ee⟩ := emb.1.1.2.2 e ec
  have inj' := gh_step_injection Z hw map tt pp aa ee inj
  intro t tp
  obtain ⟨i,ia,ti⟩ := inj'.1.2.2 t tp
  obtain ⟨z,zp,zi⟩ := (gh_step_range Z hw map tt pp (fixed i ia) ee).mpr ⟨t,tp,ti⟩
  obtain ⟨u,_,zu⟩ := emb.1.1.2.2 z (map.1 p (emb.1.1.input_mem_of_pairMember pp) z zp)
  have ui := (emb.entry_l Z hw map.1 tt mc mt zu (fixed i ia) ee).mp zi
  have eq := inj'.2 u t i ui ti
  subst u
  exact ⟨z,zp,zu⟩

#print axioms gh_step_injection
#print axioms gh_step_range
#print axioms gh_step_onto
end UltimateL.Intro.RankMarker
