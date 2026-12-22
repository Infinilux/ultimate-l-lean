import UltimateL_BranchUpsilon

/-! # The ground dense set in the countable case of Claim 2.17.2

Only the witnesses actually used by the decoder are retained in this
dense set. In particular the separating formula need not mention
stationarity or measurability. All its parameters belong to the ground.
-/
namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CollapseTrace UltimateL.CoveringInternal
universe u v
variable {M : Structure.{u}} {D : Structure.{v}}

set_predicate UniqueSlice / uniqueSliceFormula (S) in D :=
  ⟪∀ u i j, Slice_d(S,u,i) → Slice_d(S,u,j) →
    Formula.satisfies_extensionalEq_iff_eq(i,j)⟫

set_predicate TraceUnion / traceUnionFormula (Z μ s) in D :=
  ⟪∀ x, x ∈ s ↔ ∃ y ∈ Z, y ∈ μ ∧ x ∈ y⟫

set_predicate Witness / witnessFormula (δ A x Z) in D :=
  ⟪∃ μ ∈ Z, μ ∈ δ ∧ ∃ S ∈ Z, S ∈ A ∧ ∃ f ∈ Z, f ∈ A ∧
    ∃ η ∈ A, ∃ Y ∈ A, ∃ s ∈ A, ∃ i ∈ A, ∃ B ∈ A,
      UniqueSlice(S) ∧ fn0_sat_l(η,Y,f) ∧ TraceUnion(Z,μ,s) ∧
      rd_entry0_sat_l(i,B,S) ∧ s ∈ B ∧ rd_entry0_sat_l(i,x,f)⟫

theorem witness_set (z : D.Models ZF) (P δ A x : D.Domain) :
    ∃ E, ∀ Z, D.mem Z E ↔ D.mem Z P ∧ Witness (D := D) δ A x Z := by
  obtainₛ E, read := ⟪Z ∈ P | Witness(δ,A,x,Z)⟫
  exact ⟨E,read⟩

variable {a : Parameters D} (C : D.Models ZFC) (na : Nonempty {x // D.mem x a.thetaRank})
    {P R : D.Domain} {K : D.Domain → Prop}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "N" => rt_model_l a.thetaRank na
variable {j : M.Domain → (rt_model_l a.thetaRank na).Domain}
    (pe : Pe_d (M := M) («N» := rt_model_l a.thetaRank na) j)
    (n : (rt_model_l a.thetaRank na).Models KP)
    (range : ∀ x, (∃ b, j b = x) ↔ unionK D K x.val)
    (data : a.RankData (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))))
    (side : Side a (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) P R)
    (gen : Generic_d D P R P K)
    {δ : M.Domain} (cut : (j δ).val = a.delta)
include pe n range data side gen cut

/-- Membership in K prevents any further changes to the trace below μ,
even when the enumeration index itself is missing from the old model. -/
theorem coded_of_witness {X : D.Domain} {x : (N).Domain}
    (kx : K X) (witness : Witness (D := D) a.delta a.thetaRank x.val X) :
    Coded M N j δ x := by
  obtain ⟨μ,μX,μδ,S,SX,SA,f,fX,fA,η,ηA,Y,YA,s,sA,i,iA,B,BA,dis,fn,sup,entry,hit,edge⟩ :=
    witness
  have tr := v_transitive_l I data.middleRank
  have μA := tr _ (j δ).property μ (cut.symm ▸ μδ)
  obtain ⟨b,beq⟩ := (range ⟨μ,μA⟩).mpr ⟨X,kx,μX⟩
  obtain ⟨q,qeq⟩ := (range ⟨S,SA⟩).mpr ⟨X,kx,SX⟩
  obtain ⟨t,teq⟩ := (range ⟨f,fA⟩).mpr ⟨X,kx,fX⟩
  have full (x : (N).Domain) y : D.mem y x.val ↔ ∃ t : (N).Domain, (N).mem t x ∧ t.val = y :=
    ⟨fun a => ⟨⟨y,tr _ x.property _ a⟩,a,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩
  have inj : Function.Injective (fun t : (N).Domain => t.val) := fun _ _ he => Subtype.ext he
  have graph (u v w : (N).Domain) :
      Rd_entry_d (M := N) u v w ↔ Rd_entry_d (M := D) u.val v.val w.val := by
    let ρ : Env N 3 := ⟨Fin.cases u (Fin.cases v (fun _ => w)),fun _ => u⟩
    exact (rd_entry0_sat_l n.1 ρ .newest (.bound 1) (.bound 2)).symm.trans
      ((delta0_image_l («M» := N) («N» := D) Subtype.val inj full
        (rd_entry0_delta_l .newest (.bound 1) (.bound 2)) ρ).trans
        (rd_entry0_sat_l Z.1 (image_env_l («M» := N) («N» := D) Subtype.val ρ) .newest (.bound 1) (.bound 2)))
  refine ⟨b,q,t,⟨η,ηA⟩,⟨Y,YA⟩,⟨s,sA⟩,⟨i,iA⟩,?_,?_,?_,?_,?_,?_⟩
  · apply (mem_iff pe _ _).mpr
    rw [beq]
    exact show D.mem μ (j δ).val from cut.symm ▸ μδ
  · rw [qeq]
    rintro u i j ⟨A,hA,ua⟩ ⟨L,hL,ul⟩
    exact Subtype.ext (dis u.val i.val j.val ⟨A.val,(graph _ _ _).mp hA,ua⟩
      ⟨L.val,(graph _ _ _).mp hL,ul⟩)
  · rw [teq]
    let ρ : Env N 3 := ⟨Fin.cases ⟨η,ηA⟩ (Fin.cases ⟨Y,YA⟩ (fun _ => ⟨f,fA⟩)),fun _ => x⟩
    exact (fn0_sat_l n.1 ρ .newest (.bound 1) (.bound 2)).mp
      ((delta0_image_l («M» := N) («N» := D) Subtype.val inj full
        (fn0_delta_l .newest (.bound 1) (.bound 2)) ρ).mpr
        ((fn0_sat_l Z.1 (image_env_l («M» := N) («N» := D) Subtype.val ρ) .newest (.bound 1) (.bound 2)).mpr fn))
  · intro u
    change D.mem u.val s ↔ _
    rw [sup]
    constructor
    · rintro ⟨y,hy,ym,uy⟩
      obtain ⟨z,eq⟩ := (range ⟨y,tr _ μA y ym⟩).mpr ⟨X,kx,hy⟩
      have zb : M.mem z b := (mem_iff pe _ _).mpr (by rw [eq,beq]; exact ym)
      exact ⟨_,⟨z,zb,eq⟩,uy⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,uy⟩
      have ym := (mem_iff pe _ _).mp hz
      rw [beq] at ym
      obtain ⟨L,kl,yl⟩ := (range _).mp ⟨z,rfl⟩
      obtain ⟨F,_,fx,fl⟩ := gen.directed X L kx kl
      obtain ⟨V,rv⟩ := ZF.v_exists_l I Z (data.regular.isCardinal.1.mem μδ)
      have low : Low D a.delta (V_d I) X (j z).val :=
        ⟨μ,μX,μδ,V,rv,ZF.v_ordinal_mem_l I Z rv ym⟩
      exact ⟨_, ((side.order _ _).mp fx).2.2.2 _ low (((side.order _ _).mp fl).2.2.1 _ yl),
        ym,uy⟩
  · rw [qeq]
    exact ⟨⟨B,BA⟩,(graph _ _ _).mpr entry,hit⟩
  · rw [teq]
    exact (graph _ _ _).mpr edge

omit pe n range data side gen cut

/-- Local extension problem left after covering. It is entirely in the
ground, independent of any generic filter or ultrapower. -/
def CanLabel {𝒞 : OrderedPairConvention} (a : Parameters D) (ι : 𝒞.Interpretation D) : Prop :=
  ∀ x X, D.mem x a.thetaRank → a.HighCond ι X → Covers D a.smallPower x X →
    ∃ H, a.HighCond ι H ∧ EndExt D a.delta (V_d ι) H X ∧
      Witness (D := D) a.delta a.thetaRank x H

include side in
theorem dense_of_label (std : Omega_std_d a.omega) (A : a.Data I)
    (strong : D.IsStrongLimitCardinal I a.delta)
    (prepare : CanLabel a I) {x : D.Domain} (hx : D.mem x a.thetaRank) :
    ∃ E, (∀ X, D.mem X E ↔ D.mem X P ∧ Witness (D := D) a.delta a.thetaRank x X) ∧
      ∀ p, Dense_d D P R P (fun X => D.mem X E) p := by
  obtain ⟨E,read⟩ := witness_set Z P a.delta a.thetaRank x
  refine ⟨E,read,?_⟩
  intro _ q hq
  obtain ⟨Y,hy,yq,cov⟩ := lemma_2_12_native C std A strong hx ((side.carrier q).mp hq.1)
  obtain ⟨H,hh,hy',hw⟩ := prepare x Y hx hy cov
  have hp := (side.carrier H).mpr hh
  have hn : H ≠ P := fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ hp)
  exact ⟨H,⟨hp,hn,(side.order H q).mpr ⟨hp,hq.1,hy'.trans yq⟩⟩,(read H).mpr ⟨hp,hw⟩⟩

include pe n range side gen cut in
theorem coded_of_label (std : Omega_std_d a.omega) (A : a.Data I)
    (strong : D.IsStrongLimitCardinal I a.delta) (prepare : CanLabel a I)
    (x : (N).Domain) : Coded M N j δ x := by
  obtain ⟨E,read,dense⟩ := dense_of_label C side std A strong prepare x.property
  obtain ⟨p,hp⟩ := gen.inhabited
  obtain ⟨X,hx,hit⟩ := gen.meets p hp E (dense p)
  exact coded_of_witness C na pe n range A.toRankData side gen cut hx ((read X).mp hit).2

end UltimateL.Seed
