import UltimateL_WoodinGHCountableRows

/-! The tagged table and its selected component agree along the whole path, including the root. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {w R θ P I F E D G U X Y W H κ η A B x y d i j Λ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)

variable {f g h t u v a b c l k m n r s z V J₀ C L S T N Q o : M.Domain}
    (wk : M.mem w κ)
    (parts : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M := M) R W i A → GhPresented Z w R θ A)
    (union : GhIndexUnion (M := M) R W κ A)

variable (idx : Fseq_space_d J w w I) (zero : ∀ i, ¬ M.mem i z) (zw : M.mem z w)
    (family : ∀ i, M.mem i w → ∀ E, GhIndexCell (M := M) R W i E → GhPresented Z w R θ E)

variable (hw : M.IsOmega w) (tab : Fn0_d w C F)
    (valid : ∀ i A, Rd_entry_d i A F → GhTailComponent (M := M) w I W P i A)

variable (tag : GhTaggedTable (M := M) I z F G)

include Z zero zw idx hw tab valid tag in
theorem gh_tagged_path (xf : Fn0_d w w x) (zi : Rd_entry_d z i x)
    (ia : Rd_entry_d i A F) (N : M.Domain) :
    GhAt (M := M) w x G N ↔ GhAt (M := M) w x A N := by
  apply gh_at_congr
  intro n nw s sf sx U
  have si := (idx s).mpr ⟨n,nw,fn0_function_l K sf⟩
  have head j (zj : Rd_entry_d z j s) : i = j := by
    apply (fn0_function_l K xf).1.2 _ _ _ zi
    exact zj.elim fun q h => ⟨q,h.1,sx q h.2⟩
  refine (tag.2 s U).trans ((and_iff_right si).trans ⟨?_,fun su => ⟨i,A,ia,head,su⟩⟩)
  intro su
  obtain ⟨_,af⟩ := (valid _ _ ia).1.1
  obtain ⟨V,_,sv⟩ := af.2.1 s si
  obtain rfl := gh_tagged_unique Z idx zero zw hw tab valid si su
    (V := V) ⟨i,A,ia,head,sv⟩
  exact sv

include Z zero zw idx hw tab valid tag in
theorem gh_tagged_tower : GhPresentation (M := M) w P I G := by
  refine ⟨tag.1,?_,?_⟩
  · intro s n U nw sf su
    obtain ⟨_,i,A,ia,_,au⟩ := (tag.2 s U).mp su
    exact (valid i A ia).1.2.1 s n U nw sf au
  intro x xf N atG
  obtain ⟨i,iw,zi⟩ := xf.2.1 z zw
  obtain ⟨A,_,ia⟩ := tab.2.1 i iw
  exact (valid i A ia).1.2.2 x xf N
    ((gh_tagged_path Z idx zero zw hw tab valid tag xf zi ia N).mp atG)

include Z zero zw idx hw tab valid tag in
theorem gh_tagged_read (xf : Fn0_d w w x) (yf : Fn0_d w w y)
    (xy : GhTailPair (M := M) x y) (zi : Rd_entry_d z i y) :
    GhAccept (M := M) w P G y ↔ Rd_entry_d i x W := by
  obtain ⟨A,_,ia⟩ := tab.2.1 i (yf.bound_l zi).2
  have same : GhAccept (M := M) w P G y ↔ GhAccept (M := M) w P A y := by
    unfold GhAccept
    exact exists_congr fun N =>
      and_congr (gh_tagged_path Z idx zero zw hw tab valid tag yf zi ia N) Iff.rfl
  exact same.trans (((valid i A ia).2 y yf).trans (gh_pc_drop Z hw xf yf xy))

#print axioms gh_tagged_path
#print axioms gh_tagged_tower
#print axioms gh_tagged_read
end UltimateL.Intro.RankMarker
