import UltimateL_WoodinKWUnionGeneric

/-! Every bounded restriction of the single generic is realized in
the original exterior, and each requested exterior real is a member
of one of those very extensions. This includes *all* bounded cuts,
not only the cofinal family chosen during the recursion. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 950000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)

open UltimateL.Intro.WeakCollapse.OrdinaryTailProof
open UltimateL.Sealing.Levy UltimateL.Sealing.Levy.CheckedRows
open UltimateL.Intro.WeakCollapse.ProductLevy

structure GhKWCoherent (v δ P S : N.Domain) (R : M.Domain) (G : N.Domain → Prop) : Prop where
  generic : Generic_d N P S P G
  stages : ∀ α K₀ Q T,N.mem α δ → Levy W v α K₀ Q T →
    ∃ l : FullMap (extension_l N W Q T Q (fun q => N.mem q Q ∧ G q)) M,
      ∀ b y,Gval_d N Q T Q (fun q => N.mem q Q ∧ G q) b y → l.map y = e.map b
  reals : ∀ x,M.mem x R → ∃ α K₀ Q T,N.mem α δ ∧ Levy W v α K₀ Q T ∧
    ∃ l : FullMap (extension_l N W Q T Q (fun q => N.mem q Q ∧ G q)) M,
      (∀ b y,Gval_d N Q T Q (fun q => N.mem q Q ∧ G q) b y → l.map y = e.map b) ∧
      ∃ t,l.map t=x

include Z
theorem gh_kw_coherent {v δ K₁ P S : N.Domain} {R : M.Domain} {H : M.Domain → Prop}
    (hw : N.IsOmega v) (high : Levy W v δ K₁ P S) (height : e.map δ=Ω) (od : N.IsOrdinal δ)
    (gen : Generic_d N P S P (GhKWUnion e H))
    (cof : ∀ a,N.mem a δ → ∃ F,H F ∧ ∃ α K₀ Q T U,N.mem a α ∧
      GhKWStage C e (Ω:=Ω) v α K₀ Q T U ∧ (∀ y,M.mem y F ↔ ∃ q,U q ∧ e.map q=y))
    (hits : ∀ x,M.mem x R → GhKWSees C e Ω v H x) :
    GhKWCoherent C e v δ P S R (GhKWUnion e H) := by
  let G := GhKWUnion e H
  have exactPrefix {F α K₀ Q T U} (hf : H F) (st : GhKWStage C e (Ω:=Ω) v α K₀ Q T U)
      (read : ∀ y,M.mem y F ↔ ∃ q,U q ∧ e.map q=y) : U = (fun p => N.mem p Q ∧ G p) := by
    have ad : N.mem α δ := e.mem.mp (height.symm ▸ st.cut)
    exact gh_kw_exact_prefix C hw st.levy high od ad st.generic gen
      (fun p up => ⟨F,hf,(read _).mpr ⟨p,up,rfl⟩⟩)
  refine ⟨gen,?_,?_⟩
  · intro α K₀ Q T ad low
    obtain ⟨F,hf,β,K₂,B,O,U,ab,st,read⟩ := cof α ad
    have bd : N.mem β δ := e.mem.mp (height.symm ▸ st.cut)
    have inc := gh_kw_levy_inc C hw low st.levy (od.mem ad) ((od.mem bd).transitive α ab)
    have rest := exactPrefix hf st read
    let eQ := e.map Q
    obtainₛ Y,yr := ⟪p ∈ F | p ∈ eQ⟫
    have sub : M.MemberSubset Y (e.map Q) := fun p py => ((yr p).mp py).2
    have eq : (fun p => N.mem p Q ∧ G p) = (fun p => M.mem (e.map p) Y) := by
      funext p
      apply propext
      apply Iff.trans _ (yr (e.map p)).symm
      constructor
      · rintro ⟨pq,gp⟩
        have up : U p := by rw [rest]; exact ⟨inc p pq,gp⟩
        exact ⟨(read _).mpr ⟨p,up,rfl⟩,e.mem.mpr pq⟩
      · rintro ⟨pf,pq⟩
        exact ⟨e.mem.mp pq,F,hf,pf⟩
    have gu := (levy_step C low high (od.mem ad) (od.transitive α ad) hw gen).1
    change Generic_d N Q T Q (fun p => N.mem p Q ∧ G p) at gu
    rw [eq] at gu
    obtain ⟨l,_,_,fix,_⟩ := gh_larson_fibre_extension_grounded Z W e (Levy.poset W low) sub gu
    change ∃ l : FullMap (extension_l N W Q T Q (fun p => N.mem p Q ∧ G p)) M, _
    rw [eq]
    exact ⟨l,fix⟩
  · intro x xr
    obtain ⟨F,hf,α,K₀,Q,T,U,st,read,seen⟩ := hits x xr
    have rest := exactPrefix hf st read
    subst U
    exact ⟨α,K₀,Q,T,e.mem.mp (height.symm ▸ st.cut),st.levy,seen⟩

#print axioms gh_kw_coherent
end UltimateL.Intro.RankMarker
