import UltimateL_WoodinDerivedHCPointWitness

/-! # Reflecting a relative set witness through one bounded common part

The tower ultrapower in Steel 6.6(b) need only be wellfounded through
the requested ordinal. There is no map from the whole middle universe
to the outer model below. Instead, two member-full maps have the same
bounded source. That source need not model ZF (or even KP). It contains
one relative recursion certificate and a common carrier of the HC domain.
No prior identification of the quantified witness is required. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax Relative
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u v z t
variable {K : Structure.{u}} {M : Structure.{v}} {E : Structure.{z}}

/-- Read the full two-predicate language on a carrier, with unbounded
ambient quantifiers restricted only by the actual interpretation of HC. -/
private theorem commonPartTruth (e : FullMap K E) {H A B : K.Domain}
    {p : E.Domain → Prop} (read : ∀ y, E.mem y (e.map H) ↔ p y)
    {n : Nat} (φ : HcTwoFormula n) (r : Fin n → K.Domain) :
    φ.truth (fun x => K.mem x H) A B r ↔
      φ.truth p (e.map A) (e.map B) (e.map ∘ r) := by
  have casesMap {k : Nat} (x : K.Domain) (s : Fin k → K.Domain) :
      e.map ∘ Fin.cases x s = Fin.cases (e.map x) (e.map ∘ s) :=
    funext (Fin.cases rfl (fun _ => rfl))
  induction φ with
  | falsum => rfl
  | equal i j => exact e.inj.eq_iff.symm
  | member i j => exact e.mem.symm
  | holds b i => cases b <;> exact e.mem.symm
  | neg φ ih => exact not_congr (ih r)
  | conj φ ψ ih jh => exact and_congr (ih r) (jh r)
  | existsE φ ih =>
    constructor
    · rintro ⟨x,hx,hφ⟩
      exact ⟨e.map x,(read _).mp (e.mem.mpr hx),
        casesMap x r ▸ (ih (Fin.cases x r)).mp hφ⟩
    · rintro ⟨x,hx,hφ⟩
      obtain ⟨y,hy,rfl⟩ := (e.full H x).mp ((read x).mpr hx)
      exact ⟨y,hy,(ih (Fin.cases y r)).mpr ((casesMap y r).symm ▸ hφ)⟩

/-- Pull back a witness from an actual upper Jensen level, then send it
to its corresponding middle level. No `FullMap M E`, countability of
the witness, elementarity of the bounded part, or global wellfoundedness
of the middle model is assumed. -/
theorem hc_witness_of_common_bounded_level
    (l : FullMap K M) (r : FullMap K E) (ZE : E.Models ZF)
    {S ω R A H α D : K.Domain} (level : Relative.Ja_value_d S α D)
    (lowerHC : ∀ y, M.mem y (l.map H) ↔ Kh_counted_d (l.map ω) y)
    (upperHC : ∀ y, E.mem y (r.map H) ↔ Kh_counted_d (r.map ω) y)
    {n : Nat} (φ : HcTwoFormula n) (xs : Fin n → K.Domain) {B' : E.Domain}
    (witness : HcWitnessAt (r.map S) (r.map ω) (r.map R) (r.map A)
      (r.map α) B' φ (r.map ∘ xs)) :
    ∃ B, r.map B = B' ∧ HcWitnessAt (l.map S) (l.map ω) (l.map R)
      (l.map A) (l.map α) (l.map B) φ (l.map ∘ xs) := by
  obtain ⟨D',ld,inA,inB,sub,yes⟩ := witness
  have same := Relative.ja_value_unique_l (r.map S) (ZF.models_kpi_l ZE)
    (Relative.ja_value_image_l r.map r.inj r.full level) ld
  subst D'
  obtain ⟨B,Bin,rfl⟩ := (r.full D B').mp inB
  have small : K.MemberSubset B R := (image_subset_iff_l r.map r.inj r.full).mp sub
  exact ⟨B,rfl,l.map D,Relative.ja_value_image_l l.map l.inj l.full level,
    l.mem.mpr (r.mem.mp inA),l.mem.mpr Bin,
    (image_subset_iff_l l.map l.inj l.full).mpr small,
    (commonPartTruth l lowerHC φ xs).mp ((commonPartTruth r upperHC φ xs).mpr yes)⟩

/-- Once the five elementary images are identified in the common part,
the source satisfies the actual existential formula. The saved ordinal
itself need not come from the elementary map. -/
theorem hc_point_reflect_via_bounded_level
    {W : Structure.{t}} (ZW : W.Models ZF) (ZM : M.Models ZF) (ZE : E.Models ZF)
    (j : W.Domain → M.Domain)
    (elem : ∀ {n} (ψ : Formula 1 n), ψ.FreeClosed → ∀ (ρ : Env W n) (η : Env M n),
      (∀ k, j (ρ.bound k) = η.bound k) → (Formula.satisfies η ψ ↔ Formula.satisfies ρ ψ))
    (l : FullMap K M) (r : FullMap K E) {S ω R A x H α D : K.Domain}
    {S₀ ω₀ R₀ A₀ x₀ : W.Domain}
    (sEq : l.map S = j S₀) (wEq : l.map ω = j ω₀) (rEq : l.map R = j R₀)
    (aEq : l.map A = j A₀) (xEq : l.map x = j x₀)
    (ord : M.IsOrdinal (l.map α)) (level : Relative.Ja_value_d S α D)
    (lowerHC : ∀ y, M.mem y (l.map H) ↔ Kh_counted_d (l.map ω) y)
    (upperHC : ∀ y, E.mem y (r.map H) ↔ Kh_counted_d (r.map ω) y)
    (φ : HcTwoFormula 1) {B' : E.Domain}
    (witness : HcWitnessAt (r.map S) (r.map ω) (r.map R) (r.map A)
      (r.map α) B' φ (fun _ => r.map x)) :
    ∃ β B, W.IsOrdinal β ∧ HcWitnessAt S₀ ω₀ R₀ A₀ β B φ (fun _ => x₀) := by
  obtain ⟨B,_,mid⟩ := hc_witness_of_common_bounded_level l r ZE level lowerHC upperHC
    φ (fun _ => x) witness
  change HcWitnessAt (l.map S) (l.map ω) (l.map R) (l.map A) (l.map α) (l.map B) φ
    (fun _ => l.map x) at mid
  rw [sEq,wEq,rEq,aEq,xEq] at mid
  let ρ : Env W 5 := ⟨fun i => [x₀,A₀,R₀,ω₀,S₀].get i,fun _ => A₀⟩
  let η : Env M 5 := image_env_l j ρ
  have m : Formula.satisfies η (hcSavedAtPoint_m φ) :=
    (hcSavedAtPoint_truth ZM φ η).mpr ⟨l.map α,l.map B,ord,mid⟩
  exact (hcSavedAtPoint_truth ZW φ ρ).mp ((elem _ (hcSavedAtPoint_closed φ) ρ η (fun _ => rfl)).mp m)

/-- The two models need not share the whole bounded source either.
Embed that source and the well-founded outer model into a common ambient
structure; only the saved parameters and the two HC carriers have to
have equal images. The equality of the Jensen levels, and hence the
preimage of the particular set witness, are *deduced*. The ambient
model may have many more reals than either of the compared models. -/
theorem hc_witness_of_bounded_copies
    {V : Structure.{t}} (ZV : V.Models ZF)
    (l : FullMap K M) (k : FullMap K V) (e : FullMap E V)
    {S ω R A H α D : K.Domain} {S' ω' R' A' H' β : E.Domain}
    (level : Relative.Ja_value_d S α D)
    (sEq : k.map S = e.map S') (aEq : k.map A = e.map A')
    (rEq : k.map R = e.map R') (hEq : k.map H = e.map H')
    (αEq : k.map α = e.map β)
    (lowerHC : ∀ y, M.mem y (l.map H) ↔ Kh_counted_d (l.map ω) y)
    (upperHC : ∀ y, E.mem y H' ↔ Kh_counted_d ω' y)
    {n : Nat} (φ : HcTwoFormula n) (xs : Fin n → K.Domain) (ys : Fin n → E.Domain)
    (point : k.map ∘ xs = e.map ∘ ys) {B' : E.Domain}
    (witness : HcWitnessAt S' ω' R' A' β B' φ ys) :
    ∃ B, k.map B = e.map B' ∧ HcWitnessAt (l.map S) (l.map ω) (l.map R)
      (l.map A) (l.map α) (l.map B) φ (l.map ∘ xs) := by
  obtain ⟨D',ld,inA,inB,sub,yes⟩ := witness
  have lev := Relative.ja_value_image_l k.map k.inj k.full level
  rw [sEq,αEq] at lev
  have same := Relative.ja_value_unique_l (e.map S') (ZF.models_kpi_l ZV) lev
    (Relative.ja_value_image_l e.map e.inj e.full ld)
  have hit : V.mem (e.map B') (k.map D) := same.symm ▸ e.mem.mpr inB
  obtain ⟨B,Bin,bc⟩ := (k.full D _).mp hit
  have ac : V.mem (k.map A) (k.map D) := by rw [aEq,same]; exact e.mem.mpr inA
  have subV := (image_subset_iff_l e.map e.inj e.full).mpr sub
  have subK : K.MemberSubset B R := (image_subset_iff_l k.map k.inj k.full).mp
    (by rwa [bc,rEq])
  have ey : φ.truth (fun y => E.mem y H') A' B' ys := by
    have pred : (fun y => E.mem y H') = Kh_counted_d ω' := funext (fun y => propext (upperHC y))
    rwa [pred]
  have ev := (commonPartTruth e (H := H') (A := A') (B := B') (p := fun y => V.mem y (e.map H'))
    (fun _ => Iff.rfl) φ ys).mp ey
  have kv : φ.truth (fun y => V.mem y (k.map H)) (k.map A) (k.map B) (k.map ∘ xs) := by
    rwa [hEq,aEq,bc,point]
  have ck := (commonPartTruth k (H := H) (A := A) (B := B) (p := fun y => V.mem y (k.map H))
    (fun _ => Iff.rfl) φ xs).mpr kv
  exact ⟨B,bc,l.map D,Relative.ja_value_image_l l.map l.inj l.full level,l.mem.mpr (k.mem.mp ac),
    l.mem.mpr Bin,(image_subset_iff_l l.map l.inj l.full).mpr subK,
    (commonPartTruth l lowerHC φ xs).mp ck⟩

#print axioms hc_witness_of_bounded_copies

#print axioms hc_witness_of_common_bounded_level
#print axioms hc_point_reflect_via_bounded_level
end UltimateL.Intro.WeakCollapse
