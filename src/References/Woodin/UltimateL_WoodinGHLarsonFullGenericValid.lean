import UltimateL_WoodinGHLarsonDigitSeparation
import UltimateL_WoodinGHLarsonFibreChart

/-! The actual generic-code laws are absolute upward along a full
embedding: only elements of the real, order, row and name objects
are pulled back. No elementary embedding or generic existence in
the smaller model is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "K₀" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l K₀

include Z W in
theorem gh_larson_name_full_pull_valid {τ : N.Domain} {p n m : M.Domain}
    (hit : GhLarsonNamePair (e.map τ) p n m) :
    ∃ p₀ n₀ m₀, GhLarsonNamePair τ p₀ n₀ m₀ ∧
      e.map p₀=p ∧ e.map n₀=n ∧ e.map m₀=m := by
  obtain ⟨t,nt,pt⟩ := hit
  obtain ⟨p₀,t₀,pt₀,hp,rfl⟩ := @image_entry_pull_l N M K₀ Z.1 e.map e.inj e.full τ _ _ pt
  obtain ⟨n₀,m₀,tm,hN,hM⟩ := image_kpair_pull_l K₀ Z.1 e.map e.inj e.full nt
  exact ⟨p₀,n₀,m₀,⟨t₀,tm,pt₀⟩,hp,hN,hM⟩

include Z W in
theorem gh_larson_name_full_iff {τ p n m : N.Domain} :
    GhLarsonNamePair τ p n m ↔ GhLarsonNamePair (e.map τ) (e.map p) (e.map n) (e.map m) := by
  constructor
  · rintro ⟨t,nt,pt⟩
    exact ⟨e.map t,image_kpair_l e.map e.full nt,
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1 p t τ).mp pt⟩
  · intro h
    obtain ⟨p₀,n₀,m₀,h,ep,en,em⟩ := gh_larson_name_full_pull_valid Z W e h
    exact (e.inj ep) ▸ (e.inj en) ▸ (e.inj em) ▸ h

include Z W in
theorem gh_larson_forcing_shape_full_push {w A P Q B τ : N.Domain}
    (c : GhLarsonForcingShape w A P Q B τ) :
    GhLarsonForcingShape (e.map w) (e.map A) (e.map P) (e.map Q) (e.map B) (e.map τ) := by
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1
  have pull := @image_entry_pull_l N M K₀ Z.1 e.map e.inj e.full
  refine ⟨(image_subset_iff_l e.map e.inj e.full).mpr c.condition,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p q pq
    obtain ⟨p₀,q₀,pq₀,rfl,rfl⟩ := pull pq
    obtain ⟨pp,qp⟩ := c.orderBound p₀ q₀ pq₀
    exact ⟨e.mem.mpr pp,e.mem.mpr qp⟩
  · intro p pp
    obtain ⟨p₀,pp₀,rfl⟩ := (e.full P p).mp pp
    exact (entry p₀ p₀ Q).mp (c.reflexive p₀ pp₀)
  · intro p q r pq qr
    obtain ⟨p₀,q₀,pq₀,rfl,rfl⟩ := pull pq
    obtain ⟨q₁,r₀,qr₀,eq,rfl⟩ := pull qr
    exact (entry p₀ r₀ Q).mp (c.transitive p₀ q₀ r₀ pq₀ ((e.inj eq) ▸ qr₀))
  · intro p q pq qp
    obtain ⟨p₀,q₀,pq₀,rfl,rfl⟩ := pull pq
    exact congrArg e.map (c.antisymm p₀ q₀ pq₀ ((entry q₀ p₀ Q).mpr qp))
  · intro j D jD
    obtain ⟨j₀,D₀,jD₀,rfl,rfl⟩ := pull jD
    exact e.mem.mpr (c.index j₀ D₀ jD₀)
  · intro j D jD
    obtain ⟨j₀,D₀,jD₀,rfl,rfl⟩ := pull jD
    exact (image_subset_iff_l e.map e.inj e.full).mpr (c.rowSubset j₀ D₀ jD₀)
  · intro j D jD p pp
    obtain ⟨j₀,D₀,jD₀,rfl,rfl⟩ := pull jD
    obtain ⟨p₀,pp₀,rfl⟩ := (e.full P p).mp pp
    obtain ⟨q,qD,qp⟩ := c.dense j₀ D₀ jD₀ p₀ pp₀
    exact ⟨e.map q,e.mem.mpr qD,(entry q p₀ Q).mp qp⟩
  · intro j D jD p q pD qp
    obtain ⟨j₀,D₀,jD₀,rfl,rfl⟩ := pull jD
    obtain ⟨q₀,p₀,qp₀,rfl,rfl⟩ := pull qp
    exact e.mem.mpr (c.openRow j₀ D₀ jD₀ p₀ q₀ (e.mem.mp pD) qp₀)
  · intro p n m h
    obtain ⟨p₀,n₀,m₀,h₀,rfl,rfl,rfl⟩ := gh_larson_name_full_pull_valid Z W e h
    obtain ⟨pp,nw,mw⟩ := c.nameBound p₀ n₀ m₀ h₀
    exact ⟨e.mem.mpr pp,e.mem.mpr nw,e.mem.mpr mw⟩
  · intro p q n m h qp
    obtain ⟨q₀,p₀,qp₀,rfl,rfl⟩ := pull qp
    obtain ⟨p₀',n₀,m₀,h₀,hh,rfl,rfl⟩ := gh_larson_name_full_pull_valid Z W e h
    exact (gh_larson_name_full_iff Z W e).mp (c.nameOpen p₀ q₀ n₀ m₀ ((e.inj hh) ▸ h₀) qp₀)
  · intro p n m m' h h'
    obtain ⟨p₀,n₀,m₀,h₀,rfl,rfl,rfl⟩ := gh_larson_name_full_pull_valid Z W e h
    obtain ⟨p₁,n₁,m₁,h₁,pp,nn,rfl⟩ := gh_larson_name_full_pull_valid Z W e h'
    exact congrArg e.map (c.nameSingle p₀ n₀ m₀ m₁ h₀ ((e.inj pp) ▸ (e.inj nn) ▸ h₁))

include Z W in
theorem gh_larson_exact_digit_rows_full_push {w B τ : N.Domain}
    (c : ∀ n, N.mem n w → ∃ i C, GhLarsonExactDigitRow w B τ i C n) :
    ∀ n, M.mem n (e.map w) → ∃ i C, GhLarsonExactDigitRow (e.map w) (e.map B) (e.map τ) i C n := by
  intro n nw
  obtain ⟨n₀,nw₀,rfl⟩ := (e.full w n).mp nw
  obtain ⟨i,C,ic,rc⟩ := c n₀ nw₀
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1
  refine ⟨e.map i,e.map C,(entry i C B).mp ic,fun p => ⟨?_,?_⟩⟩
  · intro pc
    obtain ⟨p₀,pc₀,rfl⟩ := (e.full C p).mp pc
    obtain ⟨m,mw,h⟩ := (rc p₀).mp pc₀
    exact ⟨e.map m,e.mem.mpr mw,(gh_larson_name_full_iff Z W e).mp h⟩
  · rintro ⟨m,mw,h⟩
    obtain ⟨p₀,n₁,m₀,h₀,rfl,hn,rfl⟩ := gh_larson_name_full_pull_valid Z W e h
    exact e.mem.mpr ((rc p₀).mpr ⟨m₀,e.mem.mp mw,(e.inj hn) ▸ h₀⟩)

include Z W in
theorem gh_larson_digit_separation_full_push {w P Q τ : N.Domain}
    (src : GhLarsonDigitSeparation w P Q τ) :
    GhLarsonDigitSeparation (e.map w) (e.map P) (e.map Q) (e.map τ) := by
  intro p n m pp nw mw no
  obtain ⟨p₀,pp₀,rfl⟩ := (e.full P p).mp pp
  obtain ⟨n₀,nw₀,rfl⟩ := (e.full w n).mp nw
  obtain ⟨m₀,mw₀,rfl⟩ := (e.full w m).mp mw
  obtain ⟨r,rP,rp,b,bw,ne,positive⟩ := src p₀ n₀ m₀ pp₀ nw₀ mw₀
    (fun h => no ((gh_larson_name_full_iff Z W e).mp h))
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1
  exact ⟨e.map r,e.mem.mpr rP,(entry r p₀ Q).mp rp,e.map b,e.mem.mpr bw,
    fun he => ne (e.inj he),(gh_larson_name_full_iff Z W e).mp positive⟩

include Z W in
theorem gh_larson_generic_structure_full_push {w A P Q B τ : N.Domain}
    (src : GhLarsonGenericStructure W w A P Q B τ) :
    GhLarsonGenericStructure Z (e.map w) (e.map A) (e.map P) (e.map Q) (e.map B) (e.map τ) := by
  have c := gh_larson_forcing_shape_full_push Z W e src.shape
  have rows := gh_larson_exact_digit_rows_full_push Z W e src.digitRows
  exact ⟨c,KP.kp_function_image_l K₀ K e.map e.inj e.full src.indexed,
    rows,fun _ g => gh_larson_generic_reads_real Z c rows g⟩

#print axioms gh_larson_name_full_pull_valid
#print axioms gh_larson_forcing_shape_full_push
#print axioms gh_larson_exact_digit_rows_full_push
#print axioms gh_larson_digit_separation_full_push
#print axioms gh_larson_generic_structure_full_push
end UltimateL.Intro.RankMarker
