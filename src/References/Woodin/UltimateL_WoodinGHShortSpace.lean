import UltimateL_WoodinGHShortGraphs

/-! Assignment spaces taken in an earlier rudimentary level are closed under every
single-coordinate update in the ambient model. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {D E H G P R i j n r s m k c e f g u v x y z p q t l α : M.Domain}

theorem gh_short_update (rb : Rd_closed_d B) (xb : M.mem X B)
    (fb : M.mem f B) (ib : M.mem i B) (yb : M.mem y B)
    (ff : M.IsSetFunctionFromTo J f w X) (up : Senv_update_d J f i y g) :
    M.mem g B := by
  obtain ⟨P,pb,one⟩ := rb.exists_l K .pair ib ib ib
  obtain ⟨Q,qb,prod⟩ := gh_club_product Z rb pb xb
  obtain ⟨L,lb,cut⟩ := rb.exists_l K .diff fb qb fb
  obtain ⟨V,vb,sing⟩ := rb.exists_l K .pair yb yb yb
  have eq (j z) : Rd_entry_d j z L ↔ j ≠ i ∧ Rd_entry_d j z f := by
    constructor
    · rintro ⟨p,h,pl⟩
      obtain ⟨pf,out⟩ := (cut p).mp pl
      have jz : Rd_entry_d j z f := ⟨p,h,pf⟩
      exact ⟨fun e => out ((prod p).mpr
        ⟨j,(one j).mpr (.inl e),z,ff.output_mem_of_pairMember jz,h⟩),jz⟩
    rintro ⟨ne,p,h,pf⟩
    refine ⟨p,h,(cut p).mpr ⟨pf,?_⟩⟩
    intro pq
    obtain ⟨a,ap,b,_,ab⟩ := (prod p).mp pq
    exact ne ((kpair_injective_l M h ab).1.trans (((one a).mp ap).elim id id))
  have rl : M.IsSetRelation J L := fun p pl => ff.1.1 p ((cut p).mp pl).1
  refine gh_short_merge Z rb lb pb vb rl up.1 (fun j z => ?_)
  have a : M.mem j P ↔ j = i := (one j).trans ⟨fun h => h.elim id id,Or.inl⟩
  have b : M.mem z V ↔ z = y := (sing z).trans ⟨fun h => h.elim id id,Or.inl⟩
  rw [eq,a,b]
  exact (up.2 j z).trans or_comm

theorem gh_short_stable (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (wb : M.mem w B) (xb : M.mem X B)
    (ds : ∀ f, M.mem f D ↔ M.mem f B ∧ Fn0_d w X f) :
    GhStableSpace Z w X D := by
  intro f fd
  obtain ⟨fb,fn⟩ := (ds f).mp fd
  have ff := fn0_function_l K fn
  refine ⟨ff,fun i iw y yx g up => (ds g).mpr ⟨?_,fn0_of_function_l K (up.function_l J ff iw yx)⟩⟩
  exact gh_short_update Z rb xb fb (tb w wb i iw) (tb X xb y yx) ff up

#print axioms gh_short_update
#print axioms gh_short_stable
end UltimateL.Intro.RankMarker
