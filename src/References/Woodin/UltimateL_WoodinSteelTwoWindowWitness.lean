import UltimateL_WoodinSteelHCCutAlignment
import UltimateL_WoodinDerivedHCPointWitness

/-! # A set witness across two local wellfounded windows

Neither of the native models has to embed into the other or wholly into
the comparison structure. HC quantifiers are matched one witness at a
time using the two windows' common real set; in particular neither
window has to contain a set for the entire native HC domain. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax Relative
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v z u' v'
variable {K : Structure.{u}} {M : Structure.{v}} {V : Structure.{z}}
variable {L : Structure.{u'}} {N : Structure.{v'}}

private theorem cutCases {A B : Type _} {n : Nat} (m : A → B) (x : A) (s : Fin n → A) :
    m ∘ Fin.cases x s = Fin.cases (m x) (m ∘ s) := funext (Fin.cases rfl (fun _ => rfl))

/-- Elementary equivalence in the two-predicate HC language, on finite
tuples whose comparison images match. The predicates themselves can be
arbitrary sets in the windows, not necessarily hereditarily countable. -/
theorem steel_two_window_hc_truth_of_rigid (a : SteelHCWindow K M V) (b : SteelHCWindow L N V)
    (ext : Extensional V) (rigid : SteelRootRigid V)
    (w : a.out.map a.w = b.out.map b.w) (zero : a.out.map a.zero = b.out.map b.zero)
    (f : a.out.map a.f = b.out.map b.f) (g : a.out.map a.g = b.out.map b.g)
    (rs : a.out.map a.R = b.out.map b.R)
    {A B : K.Domain} {A' B' : L.Domain} (p : a.out.map A = b.out.map A') (q : a.out.map B = b.out.map B')
    {n : Nat} (φ : HcTwoFormula n) (xs : Fin n → K.Domain) (ys : Fin n → L.Domain)
    (same : ∀ i, a.out.map (xs i) = b.out.map (ys i)) :
    φ.truth (Kh_counted_d (a.inside.map a.w)) (a.inside.map A) (a.inside.map B) (a.inside.map ∘ xs) ↔
      φ.truth (Kh_counted_d (b.inside.map b.w)) (b.inside.map A') (b.inside.map B') (b.inside.map ∘ ys) := by
  have eq {t u : K.Domain} {v x : L.Domain} (h : a.out.map t = b.out.map v) (j : a.out.map u = b.out.map x) :
      a.inside.map t = a.inside.map u ↔ b.inside.map v = b.inside.map x := by
    rw [a.inside.inj.eq_iff,← a.out.inj.eq_iff,h,j,b.out.inj.eq_iff,b.inside.inj.eq_iff]
  have mem {t u : K.Domain} {v x : L.Domain} (h : a.out.map t = b.out.map v) (j : a.out.map u = b.out.map x) :
      M.mem (a.inside.map t) (a.inside.map u) ↔ N.mem (b.inside.map v) (b.inside.map x) := by
    rw [a.inside.mem,← a.out.mem,h,j,b.out.mem,b.inside.mem]
  induction φ with
  | falsum => rfl
  | equal i j => exact eq (same i) (same j)
  | member i j => exact mem (same i) (same j)
  | holds b i => cases b <;> first | exact mem (same i) p | exact mem (same i) q
  | neg φ ih => exact not_congr (ih xs ys same)
  | conj φ ψ ih jh => exact and_congr (ih xs ys same) (jh xs ys same)
  | existsE φ ih =>
    constructor
    · rintro ⟨x,hx,hφ⟩
      obtain ⟨x₀,y,eq₀,im,hy⟩ := steel_bounded_hc_transfer_of_rigid a b ext rigid w zero f g rs x hx
      have both := ih (Fin.cases x₀ xs) (Fin.cases y ys) (Fin.cases im same)
      rw [cutCases,cutCases,eq₀] at both
      exact ⟨b.inside.map y,hy,both.mp hφ⟩
    · rintro ⟨y,hy,hφ⟩
      obtain ⟨y₀,x,eq₀,im,hx⟩ := steel_bounded_hc_transfer_of_rigid b a ext rigid w.symm zero.symm f.symm g.symm rs.symm y hy
      have both := ih (Fin.cases x xs) (Fin.cases y₀ ys) (Fin.cases im.symm same)
      rw [cutCases,cutCases,eq₀] at both
      exact ⟨a.inside.map x,hx,both.mpr hφ⟩

/-- Elementary equivalence in the two-predicate HC language, on finite
tuples whose comparison images match. The predicates themselves can be
arbitrary sets in the windows, not necessarily hereditarily countable. -/
theorem steel_two_window_hc_truth (a : SteelHCWindow K M V) (b : SteelHCWindow L N V)
    (ext : Extensional V) (wf : WellFounded V.mem)
    (w : a.out.map a.w = b.out.map b.w) (zero : a.out.map a.zero = b.out.map b.zero)
    (f : a.out.map a.f = b.out.map b.f) (g : a.out.map a.g = b.out.map b.g)
    (rs : a.out.map a.R = b.out.map b.R)
    {A B : K.Domain} {A' B' : L.Domain} (p : a.out.map A = b.out.map A') (q : a.out.map B = b.out.map B')
    {n : Nat} (φ : HcTwoFormula n) (xs : Fin n → K.Domain) (ys : Fin n → L.Domain)
    (same : ∀ i, a.out.map (xs i) = b.out.map (ys i)) :
    φ.truth (Kh_counted_d (a.inside.map a.w)) (a.inside.map A) (a.inside.map B) (a.inside.map ∘ xs) ↔
      φ.truth (Kh_counted_d (b.inside.map b.w)) (b.inside.map A') (b.inside.map B') (b.inside.map ∘ ys) := by
  exact steel_two_window_hc_truth_of_rigid a b ext (fun h k => h.root_eq_l ext wf k)
    w zero f g rs p q φ xs ys same

/-- Obtain actual representatives of an arbitrary upper *set* witness
in both local windows. The native witness may have no HC code: Jensen
uniqueness and member-fullness supply it, not HC countability. -/
theorem steel_witness_via_native_windows (a : SteelHCWindow K M V) (b : SteelHCWindow L N V)
    (Z : V.Models ZF)
    (w : a.out.map a.w = b.out.map b.w) (zero : a.out.map a.zero = b.out.map b.zero)
    (f : a.out.map a.f = b.out.map b.f) (g : a.out.map a.g = b.out.map b.g)
    (rs : a.out.map a.R = b.out.map b.R)
    {S A α D : K.Domain} {S' A' β D' : L.Domain}
    (s : a.out.map S = b.out.map S') (p : a.out.map A = b.out.map A') (o : a.out.map α = b.out.map β)
    (lev : Relative.Ja_value_d S α D) (lev' : Relative.Ja_value_d S' β D')
    {n : Nat} (φ : HcTwoFormula n) (xs : Fin n → K.Domain) (ys : Fin n → L.Domain)
    (same : ∀ i, a.out.map (xs i) = b.out.map (ys i)) {T : N.Domain}
    (upper : HcWitnessAt (b.inside.map S') (b.inside.map b.w) (b.inside.map b.R) (b.inside.map A')
      (b.inside.map β) T φ (b.inside.map ∘ ys)) :
    ∃ B : K.Domain, ∃ B' : L.Domain, b.inside.map B' = T ∧ a.out.map B = b.out.map B' ∧
      HcWitnessAt (a.inside.map S) (a.inside.map a.w) (a.inside.map a.R) (a.inside.map A)
        (a.inside.map α) (a.inside.map B) φ (a.inside.map ∘ xs) := by
  obtain ⟨D₀,hD,inA,inB,sub,yes⟩ := upper
  obtain rfl := Relative.ja_value_unique_l (b.inside.map S') (ZF.models_kpi_l b.model)
    (Relative.ja_value_image_l b.inside.map b.inside.inj b.inside.full lev') hD
  obtain ⟨B',Bin',rfl⟩ := (b.inside.full D' T).mp inB
  have vlev := Relative.ja_value_image_l a.out.map a.out.inj a.out.full lev
  rw [s,o] at vlev
  have hv := Relative.ja_value_unique_l (b.out.map S') (ZF.models_kpi_l Z) vlev
    (Relative.ja_value_image_l b.out.map b.out.inj b.out.full lev')
  have hit : V.mem (b.out.map B') (a.out.map D) := hv.symm ▸ b.out.mem.mpr Bin'
  obtain ⟨B,Bin,im⟩ := (a.out.full D _).mp hit
  have Ain : K.mem A D := a.out.mem.mp (by rw [p,hv]; exact b.out.mem.mpr (b.inside.mem.mp inA))
  have sub' := (image_subset_iff_l b.inside.map b.inside.inj b.inside.full).mp sub
  have sv := (image_subset_iff_l b.out.map b.out.inj b.out.full).mpr sub'
  have sk : K.MemberSubset B a.R := (image_subset_iff_l a.out.map a.out.inj a.out.full).mp (by rwa [im,rs])
  exact ⟨B,B',rfl,im,a.inside.map D,Relative.ja_value_image_l a.inside.map a.inside.inj a.inside.full lev,
    a.inside.mem.mpr Ain,a.inside.mem.mpr Bin,(image_subset_iff_l a.inside.map a.inside.inj a.inside.full).mpr sk,
    (steel_two_window_hc_truth_of_rigid a b Z.1 (fun h k => steel_native_root_rigidity Z h k) w zero f g rs p im φ xs ys same).mpr yes⟩

/-- Obtain actual representatives of an arbitrary upper *set* witness
in both local windows. The native witness may have no HC code: Jensen
uniqueness and member-fullness supply it, not HC countability. -/
theorem steel_witness_via_two_windows (a : SteelHCWindow K M V) (b : SteelHCWindow L N V)
    (Z : V.Models ZF) (wf : WellFounded V.mem)
    (w : a.out.map a.w = b.out.map b.w) (zero : a.out.map a.zero = b.out.map b.zero)
    (f : a.out.map a.f = b.out.map b.f) (g : a.out.map a.g = b.out.map b.g)
    (rs : a.out.map a.R = b.out.map b.R)
    {S A α D : K.Domain} {S' A' β D' : L.Domain}
    (s : a.out.map S = b.out.map S') (p : a.out.map A = b.out.map A') (o : a.out.map α = b.out.map β)
    (lev : Relative.Ja_value_d S α D) (lev' : Relative.Ja_value_d S' β D')
    {n : Nat} (φ : HcTwoFormula n) (xs : Fin n → K.Domain) (ys : Fin n → L.Domain)
    (same : ∀ i, a.out.map (xs i) = b.out.map (ys i)) {T : N.Domain}
    (upper : HcWitnessAt (b.inside.map S') (b.inside.map b.w) (b.inside.map b.R) (b.inside.map A')
      (b.inside.map β) T φ (b.inside.map ∘ ys)) :
    ∃ B : K.Domain, ∃ B' : L.Domain, b.inside.map B' = T ∧ a.out.map B = b.out.map B' ∧
      HcWitnessAt (a.inside.map S) (a.inside.map a.w) (a.inside.map a.R) (a.inside.map A)
        (a.inside.map α) (a.inside.map B) φ (a.inside.map ∘ xs) := by
  have _ := wf
  exact steel_witness_via_native_windows a b Z w zero f g rs s p o lev lev' φ xs ys same upper

#print axioms steel_witness_via_native_windows
#print axioms steel_two_window_hc_truth
#print axioms steel_witness_via_two_windows
end UltimateL.Intro.WeakCollapse
