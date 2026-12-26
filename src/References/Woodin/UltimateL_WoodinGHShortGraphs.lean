import UltimateL_WoodinGHShortTruth

/-! Filling with a default and changing one variable are rudimentary.
The domain may be the entire internal omega. -/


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

theorem gh_short_merge (rb : Rd_closed_d B) (fb : M.mem f B) (xb : M.mem X B) (yb : M.mem Y B)
    (rf : M.IsSetRelation J f) (rg : M.IsSetRelation J g)
    (read : ∀ i y, Rd_entry_d i y g ↔ Rd_entry_d i y f ∨ (M.mem i X ∧ M.mem y Y)) :
    M.mem g B := by
  obtain ⟨P,pb,prod⟩ := gh_club_product Z rb xb yb
  obtain ⟨U,ub,un⟩ := rb.union_l K fb pb
  have eq : g = U := by
    apply Z.1.eq_of_same_members
    intro p
    rw [un]
    constructor
    · intro pg
      obtain ⟨i,y,h⟩ := rg p pg
      rcases (read i y).mp ⟨p,h,pg⟩ with ⟨t,r,tf⟩|⟨ix,yy⟩
      · exact .inl (kpair_unique_l M Z.1 r h ▸ tf)
      exact .inr ((prod p).mpr ⟨i,ix,y,yy,h⟩)
    have back (i y) (pair : KPair_d M p i y) (iy : Rd_entry_d i y g) : M.mem p g := by
      obtain ⟨t,r,tg⟩ := iy
      exact kpair_unique_l M Z.1 r pair ▸ tg
    rintro (pf|pp)
    · obtain ⟨i,y,h⟩ := rf p pf
      exact back i y h ((read i y).mpr (.inl ⟨p,h,pf⟩))
    obtain ⟨i,ix,y,yy,h⟩ := (prod p).mp pp
    exact back i y h ((read i y).mpr (.inr ⟨ix,yy⟩))
  exact eq.symm ▸ ub

theorem gh_short_fill (hw : M.IsOmega w) (rb : Rd_closed_d B) (wb : M.mem w B)
    (nb : M.mem n B) (eb : M.mem e B) (sb : M.mem s B) (nw : M.mem n w)
    (par : M.IsSetFunctionFromTo J s n X) (fill : Senv_fill_d J w e n s f) :
    M.mem f B := by
  have sn : M.MemberSubset n w := (hw.isOrdinal K).transitive n nw
  obtain ⟨m,mb,tail⟩ := rb.exists_l K .diff wb nb wb
  obtain ⟨P,pb,sing⟩ := rb.exists_l K .pair eb eb eb
  refine gh_short_merge Z rb sb mb pb par.1.1 fill.1 (fun i y => ?_)
  refine Iff.trans (fill.2 i y) ?_
  constructor
  · rintro ⟨iw,⟨_,h⟩|⟨ni,ye⟩⟩
    · exact .inl h
    exact .inr ⟨(tail i).mpr ⟨iw,ni⟩,(sing y).mpr (.inl ye)⟩
  rintro (h|⟨im,yp⟩)
  · have hin := par.input_mem_of_pairMember h
    exact ⟨sn i hin,.inl ⟨hin,h⟩⟩
  obtain ⟨iw,ni⟩ := (tail i).mp im
  exact ⟨iw,.inr ⟨ni,((sing y).mp yp).elim id id⟩⟩

#print axioms gh_short_merge
#print axioms gh_short_fill
end UltimateL.Intro.RankMarker
