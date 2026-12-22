import UltimateL_Intro_WeakDefinition

/-!
# Combining two UB parameters by a join, inside the smaller model

The join is taken in the ambient model, where closure under tagged
joins is already proved. Its two decoding formulas are internal to
the smaller model. No agreement about the definition of Γ is required.
-/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {w R Γ A X τ f S x : M.Domain}
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


open Wadge
variable {z d B E : M.Domain}


theorem baire_ob (real : Baire_d I w R) (e : M.Domain) : Ob_d (M := M) e R := by
  let φ : UnarySchema 1 := {code := closedₛ baire_m (𝒞 := kpair_convention_l) (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => w,fun _ => e⟩
  apply ob_closed_l Z e φ ρ (fun _ => ob_ordinal_l Z e (real.1.isOrdinal (ZF.modelsKP Z)))
  intro a
  simp only [schema_read,φ]
  exact (baire_sat_l I Z.1 (ρ.push a) (.bound 1) .newest).trans
    ⟨fun h => baire_unique_l I Z.1 h real, fun eq => eq.symm ▸ real⟩

set_predicate ReadTag / readTag_m (w R z d E A) in M using Z.1 :=
  ⟪∀ y, y ∈ A ↔ y ∈ R ∧ ∃ x ∈ R, Shift(w,x,y) ∧ rd_entry0_sat_l(z,d,x) ∧ x ∈ E⟫

theorem read_ob (real : Baire_d I w R) (hz : M.mem z w) (hd : M.mem d w)
    (read : ReadTag (M := M) w R z d E A) : Ob_d (M := M) E A := by
  let φ : UnarySchema 5 :=
    {code := closedₛ readTag_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest}
  let ρ : Env M 5 := ⟨fun i => [w,R,z,d,E].get i,fun _ => E⟩
  have om := ob_ordinal_l Z E (real.1.isOrdinal (ZF.modelsKP Z))
  have zero := ob_ordinal_l Z E (real.1.members_areOrdinals (ZF.modelsKP Z) z hz)
  have digit := ob_ordinal_l Z E (real.1.members_areOrdinals (ZF.modelsKP Z) d hd)
  have coded : ∀ i, Ob_d (M := M) E (ρ.bound i) :=
    Fin.cases om (Fin.cases (baire_ob Z real E) (Fin.cases zero
      (Fin.cases digit (Fin.cases (ob_parameter_l Z E) (fun i => i.elim0)))))
  apply ob_closed_l Z E φ ρ coded
  intro a
  simp only [schema_read,φ]
  apply (readTag_sat_l Z (ρ.push a) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest).trans
  exact ⟨fun h => Z.1.eq_of_same_members a A fun y => (h y).trans (read y).symm,
    fun eq => eq.symm ▸ read⟩

/-- The only parameter-closure property needed for the induction. -/
def Joins (Γ : M.Domain) : Prop :=
  ∀ A', M.mem A' Γ → ∀ B', M.mem B' Γ →
    ∃ C', M.mem C' Γ ∧ Ob_d (M := M) C' A' ∧ Ob_d (M := M) C' B'

section Pull
variable {N : Structure.{v}} (W : N.Models ZF) {e : N.Domain → M.Domain}
    (j : Im_d e) {v r b a c l i k : N.Domain}
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include j Z in
theorem tag_by_image (hr : Baire_d J v r) (zero : ∀ x', ¬N.mem x' i) (hi : N.mem i v)
    (hk : N.mem k v) (sub : N.MemberSubset a r)
    (reconstruct : ∀ x', M.mem x' (e r) → ∀ y, M.mem y (e r) → Shift (M := M) (e v) x' y →
      Entry_d M (e i) (e k) x' → (M.mem x' (e l) ↔ M.mem y (e a))) :
    Ob_d (M := N) l a := by
  apply read_ob W hr hi hk
  have mem := @image_member_l _ _ e j.inj j.full
  have edge x' := image_entry_iff_l e j.inj j.full (KP.exists_pair (ZF.modelsKP W)) Z.1 i k x'
  intro y
  constructor
  · intro ya
    have yr := sub y ya
    obtain ⟨x',xr,ex,sh⟩ := prepend_real W hr zero hk yr
    exact ⟨yr,x',xr,sh,ex,mem.mp ((reconstruct _ (mem.mpr xr) _ (mem.mpr yr)
      ((shift_image Z W j).mp sh) ((edge _).mp ex)).mpr (mem.mpr ya))⟩
  · rintro ⟨yr,x',xr,sh,ex,xl⟩
    exact mem.mp ((reconstruct _ (mem.mpr xr) _ (mem.mpr yr)
      ((shift_image Z W j).mp sh) ((edge _).mp ex)).mp (mem.mpr xl))

include j W in
theorem joins_of_ambient (real : Baire_d I w (e r))
    (good : TopGamma (M := M) w (e r) (e b)) : Joins (M := N) b := by
  obtain ⟨v',hr⟩ := reflect_reals Z W j real
  obtain rfl := real.1.eq_l Z.1 (image_omega_kp_l e j.inj j.full W (ZF.modelsKP Z) hr.1)
  obtain ⟨i',zero,hi⟩ := hr.1.1.1
  obtain ⟨k',succ,hk⟩ := hr.1.1.2 i' hi
  have mem := @image_member_l _ _ e j.inj j.full
  have ne : e i' ≠ e k' := fun eq => zero i' ((j.inj eq).symm ▸ ((succ i').mpr (.inr (fun _ => Iff.rfl))))
  have h := Parameters.pull j (r := r) (b := b) (parameters Z real good)
  intro a' ha c' hc
  obtain ⟨t,tag⟩ := tagged_exists Z (e v') (e i') (e k') (e r) (e a') (e c')
  have ht := tag.mem Z real good (mem.mpr hi) (mem.mpr hk) (mem.mpr ha) (mem.mpr hc)
  obtain ⟨l',hl,rfl⟩ := (j.full b t).mp ht
  refine ⟨l',hl,tag_by_image Z W j hr zero hi hi (h.subsets _ ha) ?_,
    tag_by_image Z W j hr zero hi hk (h.subsets _ hc) ?_⟩
  · intro x' hx y' hy sh ex
    refine (tag.read Z real hx hy sh).trans ⟨?_,fun a₀ => .inl ⟨ex,a₀⟩⟩
    rintro (⟨_,a₀⟩|⟨ed,_⟩)
    · exact a₀
    · exact (ne (((real.2 x').mp hx).1.2 _ _ _ ex ed)).elim
  · intro x' hx y' hy sh ex
    refine (tag.read Z real hx hy sh).trans ⟨?_,fun c₀ => .inr ⟨ex,c₀⟩⟩
    rintro (⟨ed,_⟩|⟨_,c₀⟩)
    · exact (ne (((real.2 x').mp hx).1.2 _ _ _ ed ex)).elim
    · exact c₀

end Pull
end UltimateL.Intro.WeakCollapse
