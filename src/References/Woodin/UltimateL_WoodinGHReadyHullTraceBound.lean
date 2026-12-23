import UltimateL_WoodinGHNativeJensenReadyBound
import UltimateL_WoodinGHNativeJensenSuccessor
import UltimateL_WoodinGHNoRealList
import UltimateL_WoodinRemark44JensenCover
import YesMetaZFC.SetTheory.InnerModel.Relative.OrdinalSupport

/-! An upper bound on a ready Jensen witness comes from the ordinal
trace of its hull, not from the size of the full real-containing hull.
The abstract threshold statements here keep the actual internal
functions and the ambient cardinal bound explicit. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Even the collapsed transitive hull is not a model-internal countable
set (or well-orderable at all) if it contains the actual Baire reals. -/
theorem gh_real_hull_not_ordinal_small {w R H η : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (or : M.IsOrdinal η) (rh : M.MemberSubset R H) :
    ¬ M.CardinalLessOrEqual J H η := by
  rintro ⟨f,ff⟩
  obtainₛ U,p := ⟪η ∪ H⟫
  obtainₛ D,_rel,rd := ⟪i,x ∈ U | rd_entry0_sat_l(x,i,f)⟫ using J
  obtain ⟨x,xr,miss⟩ := gh_no_real_list Z real ad dc or (F := D)
    (fun i y z iy iz => ff.2 y z i ((rd i y).mp iy).2.2 ((rd i z).mp iz).2.2)
  obtain ⟨i,ie,xi⟩ := ff.1.2.2 x (rh x xr)
  exact miss ⟨i,ie,(rd i x).mpr ⟨(p i).mpr (.inl ie),(p x).mpr (.inr (rh x xr)),xi⟩⟩

/-- Precisely the images of the ordinals of the collapsed structural model
can be bounded; the other images need not belong to the small carrier. -/
theorem gh_ready_hull_ordinal_trace_injects {β S T U j D : M.Domain}
    (lev : Ja_d S β T) (tr : M.TransitiveSet T)
    (st : M.mem S T) (ready : GhReadyAt (M := M) S T st)
    (jF : M.IsSetInjectionFromTo J j T U)
    (trc : ∀ a y, M.mem a T → M.IsOrdinal a → Rd_entry_d a y j → M.mem y D) :
    M.CardinalLessOrEqual J β D := by
  have ht := (gh_native_jensen_ready_height Z lev tr st ready).2
  obtainₛ (point) H,hf,read := ⟪i ∈ β ↦ v ∈ D | rd_entry0_sat_l(i,v,j)⟫ using J
  case value =>
    intro i ib
    obtain ⟨it,io⟩ := (ht i).mp ib
    obtain ⟨v,_,iv⟩ := jF.1.2.2 i it
    exact ⟨v,trc i v it io iv,iv,fun b hb => jF.1.1.2 i v b iv hb⟩
  exact ⟨H,hf,fun a b z az bz => jF.2 a b z ((read a z).mp az).2 ((read b z).mp bz).2⟩

theorem gh_ready_hull_below_hartogs_of_trace {β S T U j D w Ω : M.Domain}
    (lev : Ja_d S β T) (tr : M.TransitiveSet T)
    (st : M.mem S T) (ready : GhReadyAt (M := M) S T st)
    (jF : M.IsSetInjectionFromTo J j T U)
    (trc : ∀ a y, M.mem a T → M.IsOrdinal a → Rd_entry_d a y j → M.mem y D)
    (small : M.CardinalLessOrEqual J D w) (hart : M.IsHartogsNumber J Ω w) :
    M.mem β Ω := by
  obtain ⟨f,ff⟩ := gh_ready_hull_ordinal_trace_injects Z lev tr st ready jF trc
  obtain ⟨g,gf⟩ := small
  exact (hart.2 β lev.1).mpr (ZF.exists_compositionInjection Z J ff gf)

theorem gh_ready_hull_below_cardinal_of_trace {β S T U j D ℓ κ : M.Domain}
    (lev : Ja_d S β T) (tr : M.TransitiveSet T)
    (st : M.mem S T) (ready : GhReadyAt (M := M) S T st)
    (jF : M.IsSetInjectionFromTo J j T U)
    (trc : ∀ a y, M.mem a T → M.IsOrdinal a → Rd_entry_d a y j → M.mem y D)
    (small : M.CardinalLessOrEqual J D ℓ) (lt : M.mem ℓ κ)
    (card : M.IsCardinal J κ) :
    M.mem β κ := by
  obtain ⟨f,ff⟩ := gh_ready_hull_ordinal_trace_injects Z lev tr st ready jF trc
  obtain ⟨g,gf⟩ := small
  have le := ZF.exists_compositionInjection Z J ff gf
  have no : ¬ M.CardinalLessOrEqual J κ ℓ := fun kl =>
    card.2 ℓ lt (ZF.equinumerous_of_cardinalLessOrEqual Z J
      (ZF.exists_inclusionInjection Z J (card.1.transitive.memberSubset lt)) kl)
  rcases KP.ordinal_trichotomy_l K lev.1 card.1 with eq|bk|kb
  · exact (no (eq ▸ le)).elim
  · exact bk
  · obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection Z J (lev.1.transitive.memberSubset kb)
    obtain ⟨h,hh⟩ := le
    exact (no (ZF.exists_compositionInjection Z J ii hh)).elim

/-- The real-surjection conclusion of the reflected-hull theorem by itself
allows true Jensen layers containing any prescribed ordinal below Θ.
It does not assert that these examples satisfy the original ready query. -/
theorem gh_real_surjected_jensen_contains_prescribed_ordinal {w R θ A S ℓ : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (lt : M.mem ℓ θ) :
    ∃ γ U F, M.mem γ θ ∧ Ja_d S γ U ∧ M.mem ℓ U ∧
      M.IsSetFunctionFromTo J F R U ∧ M.IsSetSurjectiveOnto J F R U := by
  obtain ⟨γ,gt,lg⟩ := (gh_theta_limit Z real th).2.2 ℓ lt
  let z := ZF.models_kpi_l Z
  have go := th.1.mem gt
  obtain ⟨U,lv⟩ := ja_value_exists_l S z γ
  obtain ⟨F,ff,fo⟩ := ja_below_theta_surjected_by_reals Z real th gt ar seed ⟨go,lv⟩
  exact ⟨γ,U,F,gt,⟨go,lv⟩,ja_ordinal_subset_l z seed.transitive go lv ℓ lg,ff,fo⟩

#print axioms gh_real_hull_not_ordinal_small
#print axioms gh_ready_hull_below_hartogs_of_trace
#print axioms gh_ready_hull_below_cardinal_of_trace
#print axioms gh_real_surjected_jensen_contains_prescribed_ordinal
end UltimateL.Intro.RankMarker
