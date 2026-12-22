import UltimateL_SteelSupportTransport
import UltimateL_SteelInternalOrbit

/-! Coding an arbitrary predecessor by truncation on the ground model's
tagged finite sequences. The orbit for a string of length k has length
k+1, so even the root retains its final coordinate. -/

namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable {w X Y q : M.Domain}

/-- Only the inclusion of all tagged words and the action on nonempty
words are needed for the orbit embedding. -/
def TaggedPrefix (w X Y q : M.Domain) : Prop :=
  (∀ k s z, M.mem k w → Fn0_d (M := M) k X s → KPair_d M z k s → M.mem z Y) ∧
  ∀ k s m t z z', M.mem k w → M.mem m w → M.SuccessorOf k m →
    Fn0_d (M := M) k X s → Fn0_d (M := M) m X t →
    (∀ a, M.mem a m → ∀ y, Rd_entry_d (M := M) a y t ↔ Rd_entry_d (M := M) a y s) →
    KPair_d M z k s → KPair_d M z' m t → Rd_entry_d (M := M) z z' q

include Z in
theorem exists_tagged_prefix (hw : M.IsOmega w) (X : M.Domain) :
    ∃ Y q, Fn0_d (M := M) Y Y q ∧ TaggedPrefix (M := M) w X Y q := by
  obtain ⟨_,Y,q,_,mem,fn,step⟩ := tagged_layer_support_exists Z (Z₀ := X) hw
  refine ⟨Y,q,fn,fun k s z hk fs hs => (mem z).mpr ⟨k,s,hk,fs,hs⟩,?_⟩
  intro k s m t z z' hk hm succ
  exact step k s m t z z' hk hm (fun a => (succ a).trans
    (or_congr_right ⟨Z.1.eq_of_same_members _ _,fun h => h ▸ fun _ => Iff.rfl⟩))

include Z in
theorem TaggedPrefix.image {N : Structure.{u}} (ZN : N.Models ZF) (e : FullMap M N)
    (hw : M.IsOmega w) (tag : TaggedPrefix (M := M) w X Y q) :
    TaggedPrefix (M := N) (e.map w) (e.map X) (e.map Y) (e.map q) := by
  let J := kp_pair_l (ZF.modelsKP ZN)
  have om := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZN) hw
  have pull {k s z} (hk : N.mem k (e.map w)) (fs : Fn0_d (M := N) k (e.map X) s)
      (pair : KPair_d N z k s) :
      ∃ a b c, M.mem a w ∧ Fn0_d (M := M) a X b ∧ KPair_d M c a b ∧
        e.map a = k ∧ e.map b = s ∧ e.map c = z := by
    obtain ⟨a,b,ha,fb,rfl,rfl⟩ := image_finite_function_pull_l Z ZN e.map e.inj e.full
      hw om hk (fn0_function_l (ZF.modelsKP ZN) fs)
    obtain ⟨c,hc⟩ := I.total a b
    exact ⟨a,b,c,ha,fn0_of_function_l (ZF.modelsKP Z) fb,hc,rfl,rfl,
      J.unique (image_kpair_l e.map e.full hc) pair⟩
  constructor
  · intro k s z hk fs pair
    obtain ⟨a,b,c,ha,fb,hc,rfl,rfl,rfl⟩ := pull hk fs pair
    exact e.mem.mpr (tag.1 a b c ha fb hc)
  · intro k s m t z z' hk hm succ fs ft pre h h'
    obtain ⟨a,b,c,ha,fb,hc,rfl,rfl,rfl⟩ := pull hk fs h
    obtain ⟨l,r,d,hl,fr,hd,rfl,rfl,rfl⟩ := pull hm ft h'
    apply mapped_edge e
    apply tag.2 a b l r c d ha hl _ fb fr _ hc hd
    · intro v
      constructor
      · intro hv
        rcases (succ _).mp (e.mem.mpr hv) with vl | eq
        · exact .inl (e.mem.mp vl)
        · have same : v = l := e.inj (ZN.1.eq_of_same_members _ _ eq)
          exact .inr (same ▸ fun _ => Iff.rfl)
      · rintro (vl | eq)
        · exact e.mem.mp ((succ _).mpr (.inl (e.mem.mpr vl)))
        · obtain rfl := Z.1.eq_of_same_members _ _ eq
          exact e.mem.mp ((succ _).mpr (.inr (fun _ => Iff.rfl)))
    · intro v hv y
      have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
      exact (edge v y r).trans ((pre _ (e.mem.mpr hv) (e.map y)).trans (edge v y b).symm)

#print axioms TaggedPrefix.image
end UltimateL.Sealing.Measure
