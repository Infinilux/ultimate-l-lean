import ColumnPrunedCellFamily
import YesMetaZFC.SetTheory.Card.Cofinality.Existence
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
import YesMetaZFC.SetTheory.Card.Aleph.Recursion
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

include Z in
theorem pruned_cofinal_regulars (AC:M.Models ZFC) {w cap:M.Domain}
    (hw:M.IsOmega w) (card:M.IsLimitCardinal J cap) (wc:M.mem w cap):
    ∀a,M.mem a cap→∃lam,M.mem lam cap∧M.mem a lam∧M.mem w lam∧M.IsRegularCardinal J lam:=by
  intro a ac
  obtain ⟨b,bc⟩:=Structure.IsOrdinalMaximum.exists_of_mem Z.1 card.1.1 ac wc
  have bd:=bc.mem ac wc
  obtain ⟨mu,md,mc,bm⟩:=card.2 b bd
  have am:=bc.left_mem_or_eq.elim (fun ab=>mc.1.transitive b bm a ab) (fun e=>e ▸ bm)
  have wm:=bc.right_mem_or_eq.elim (fun wb=>mc.1.transitive b bm w wb) (fun e=>e ▸ bm)
  obtain ⟨lam,sc,_⟩:=ZF.cardinalSuccessor_existsUnique Z J mc.1
  obtain ⟨nu,nd,nc,mn⟩:=card.2 mu md
  have ld:M.mem lam cap:=(sc.2.2 nu nc mn).elim
    (fun e=>e.symm ▸ nd) (fun h=>card.1.1.transitive nu nd lam h)
  have mi:M.IsInfiniteCardinal J w mu:=⟨mc,ZF.exists_inclusionInjection Z J (mc.1.transitive.memberSubset wm)⟩
  exact ⟨lam,ld,sc.1.1.transitive mu sc.2.1 a am,sc.1.1.transitive mu sc.2.1 w wm,
    ZFC.cardinal_succ_regular_l J AC hw mi sc⟩

include Z in
/-- Actual internal clock set and, in the singular case, a true
cofinal schedule of regular clocks. The tag length is itself regular
and strictly above omega. -/
theorem pruned_clock_schedule (AC:M.Models ZFC) {w cap:M.Domain}
    (hw:M.IsOmega w) (card:M.IsLimitCardinal J cap) (wc:M.mem w cap)
    (noc:¬∃F,M.IsSetFunctionFromTo J F w cap∧∀a,M.mem a cap→∃i y,M.mem i w∧Rd_entry_d i y F∧M.mem a y):
    ∃I0,(∀lam,M.mem lam I0→M.mem w lam∧M.IsRegularCardinal J lam∧M.MemberSubset lam cap)∧
      (M.mem cap I0 ∨ ∃rho H,M.mem rho I0∧M.mem rho cap∧M.IsSetFunctionFromTo J H rho I0∧
         (∀i lam,Rd_entry_d i lam H→M.mem lam cap)∧
         ∀a,M.mem a cap→∃i lam,M.mem i rho∧Rd_entry_d i lam H∧M.mem a lam) :=by
  obtainₛ C,cs:=⟪succₛ(cap)⟫
  obtainₛ I0,ir:=⟪a∈C | w∈a∧Formula.satisfies_isRegularCardinal_iff(a)⟫ using J
  have read lam:M.mem lam I0↔M.mem w lam∧M.IsRegularCardinal J lam∧(M.mem lam cap∨lam=cap):=by
    refine (ir lam).trans ⟨?_,?_⟩
    · rintro ⟨lc,wl,rl⟩
      exact ⟨wl,rl,((cs lam).mp lc).elim Or.inl (fun eq=>.inr (Z.1.eq_of_same_members _ _ eq))⟩
    · rintro ⟨wl,rl,lc|rfl⟩
      · exact ⟨(cs lam).mpr (.inl lc),wl,rl⟩
      · exact ⟨(cs lam).mpr (.inr (fun _=>Iff.rfl)),wl,rl⟩
  have support lam (ll:M.mem lam I0):M.mem w lam∧M.IsRegularCardinal J lam∧M.MemberSubset lam cap:=by
    obtain ⟨wl,reg,le⟩:=(read lam).mp ll
    exact ⟨wl,reg,le.elim (fun lc=>card.1.1.transitive.memberSubset lc) (fun e=>e ▸ fun _ h=>h)⟩
  refine ⟨I0,support,?_⟩
  by_cases reg:M.IsRegularCardinal J cap
  · exact .inl ((read cap).mpr ⟨wc,reg,.inr rfl⟩)
  have inf:M.IsInfiniteCardinal J w cap:=⟨card.1,ZF.exists_inclusionInjection Z J (card.1.1.transitive.memberSubset wc)⟩
  have lim:=ZF.infiniteCardinal_isLimitOrdinal Z J hw (ZF.omega_cardinal_l J Z hw) inf
  obtain ⟨rho,cf⟩:=ZF.cofinality_exists_l J Z lim
  obtain ⟨F,fc⟩:=cf.hasCofinalSequence
  have ff:=fc.isSetFunctionFromTo
  obtain ⟨A,ar,au⟩:=fc.isLimit.2.2
  have un a (ac:M.mem a cap):∃i y,M.mem i rho∧Rd_entry_d i y F∧M.mem a y:=by
    obtain ⟨y,ya,ay⟩:=(au a).mp ac
    obtain ⟨i,iy⟩:=(ar y).mp ya
    exact ⟨i,y,ff.input_mem_of_pairMember iy,iy,ay⟩
  have rc:M.mem rho cap:=by
    rcases cf.minimal (lim.hasCofinalOrdinalSequence_self Z J) with eq|lt
    · exact (reg (eq ▸ cf)).elim
    · exact lt
  have rr:=cf.isRegularCardinal Z J
  have wr:M.mem w rho:=by
    rcases KP.ordinal_trichotomy_l K (hw.isOrdinal K) rr.isCardinal.1 with eq|lt|gt
    · exact (noc ⟨F,eq.symm ▸ ff,fun a ac=>by
        obtain ⟨i,y,ir,iy,ay⟩:=un a ac; exact ⟨i,y,eq.symm ▸ ir,iy,ay⟩⟩).elim
    · exact lt
    · exact (KP.mem_irrefl_d K rho ((hw.subset_limitOrdinal K rr.isLimitOrdinal) rho gt)).elim
  have ri: M.mem rho I0:=(read rho).mpr ⟨wr,rr,.inl rc⟩
  have find y (yc:M.mem y cap):∃lam,M.mem lam I0∧M.mem lam cap∧M.mem y lam∧
      ∀b,M.mem b I0→M.mem b cap→M.mem y b→¬M.mem b lam:=by
    obtain ⟨lam,lc,yl,wl,rg⟩:=pruned_cofinal_regulars Z AC hw card wc y yc
    obtainₛ Y,yr:=⟪b∈cap | b∈I0∧y∈b⟫
    obtain ⟨a,ay,mn⟩:=KP.mem_minimal_exists_d K ⟨lam,(yr lam).mpr ⟨lc,(read lam).mpr ⟨wl,rg,.inl lc⟩,yl⟩⟩
    obtain ⟨ac,ai,ya⟩:=(yr a).mp ay
    exact ⟨a,ai,ac,ya,fun b bi bc yb=>mn b ((yr b).mpr ⟨bc,bi,yb⟩)⟩
  obtainₛ (point) H,hf,hr:=⟪i∈rho ↦ lam∈I0 |
    lam∈I0∧lam∈cap∧∃y,rd_entry0_sat_l(i,y,F)∧y∈lam∧
    ∀b∈I0,b∈cap→y∈b→b∉lam⟫ using J
  case neg.total =>
    intro i ir
    obtain ⟨y,yc,iy⟩:=ff.2.2 i ir
    obtain ⟨lam,li,lc,yl,least⟩:=find y yc
    exact ⟨lam,li,lc,y,iy,yl,least⟩
  case neg.unique =>
    intro i _iρ lam b one two
    obtain ⟨li,lc,y,iy,yl,least⟩:=one
    obtain ⟨bi,bc,t,it,tb,bmin⟩:=two
    obtain rfl:=ff.1.2 _ _ _ iy it
    rcases card.1.1.compare_eq_l Z.1 lc bc with eq|lt|gt
    · exact eq
    · exact (bmin lam li lc yl lt).elim
    · exact (least b bi bc tb gt).elim
  refine .inr ⟨rho,H,ri,rc,hf,fun i lam il=>((hr i lam).mp il).2.2.1,?_⟩
  intro a ac
  obtain ⟨i,y,ir,iy,ay⟩:=un a ac
  obtain ⟨lam,_li,il⟩:=hf.2.2 i ir
  obtain ⟨_,_,lc,t,it,tl,_⟩:=(hr i lam).mp il
  obtain rfl:=ff.1.2 _ _ _ iy it
  exact ⟨i,lam,ir,il,(card.1.1.mem lc).transitive y tl a ay⟩
#print axioms pruned_clock_schedule
end UltimateL.RouteCol
