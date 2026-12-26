import ColumnPrunedCopyImage
import ColumnPrunedHODSource

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.UBScaleSource
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (e:FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
set_option maxHeartbeats 4500000

theorem pruned_child_chart_image {U G a X R α F:N.Domain}
    (ch:ChildChart W U G a X R α F):
    ChildChart Z (e.map U) (e.map G) (e.map a) (e.map X) (e.map R) (e.map α) (e.map F):=by
  let en:=image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  obtain ⟨xs,rel,rr,oα,ff,wr,onto⟩:=ch
  have fn:=KP.kp_function_from_to_image_l k K e.map e.inj e.full (fn0_function_l k ff)
  refine ⟨?_,?_,?_,(KP.kp_ord_image_l k K e.map e.inj e.full).mp oα,fn0_of_function_l K fn,?_,
    Wadge.move_onto W Z e.inj e.full onto⟩
  · intro q
    constructor
    · intro qx
      obtain ⟨b,bx,rfl⟩:=(e.full X q).mp qx
      exact ⟨e.mem.mpr ((xs b).mp bx).1,(en b a G).mp ((xs b).mp bx).2⟩
    · rintro ⟨qu,qa⟩
      obtain ⟨b,bu,rfl⟩:=(e.full U q).mp qu
      exact e.mem.mpr ((xs b).mpr ⟨bu,(en b a G).mpr qa⟩)
  · intro p pr
    obtain ⟨q,qr,rfl⟩:=(e.full R p).mp pr
    obtain ⟨u,v,uv⟩:=rel q qr
    exact ⟨e.map u,e.map v,image_kpair_l e.map e.full uv⟩
  · intro i j
    constructor
    · intro ij
      obtain ⟨i',j',ij',rfl,rfl⟩:=image_entry_pull_l k Z.1 e.map e.inj e.full ij
      obtain ⟨ix,jx,ij⟩:=(rr i' j').mp ij'
      exact ⟨e.mem.mpr ix,e.mem.mpr jx,e.mem.mpr ij⟩
    · rintro ⟨ix,jx,ij⟩
      obtain ⟨i',ix',rfl⟩:=(e.full X i).mp ix
      obtain ⟨j',jx',rfl⟩:=(e.full X j).mp jx
      exact (en i' j' R).mp ((rr i' j').mpr ⟨ix',jx',e.mem.mp ij⟩)
  · refine ⟨fn.1,fn.2.1,?_⟩
    intro b β bβ
    obtain ⟨b',β',bβ',rfl,rfl⟩:=image_entry_pull_l k Z.1 e.map e.inj e.full bβ
    obtain ⟨oβ,sup⟩:=wr.2.2 b' β' bβ'
    refine ⟨(KP.kp_ord_image_l k K e.map e.inj e.full).mp oβ,?_⟩
    intro c
    constructor
    · intro cb
      obtain ⟨c',cb',rfl⟩:=(e.full β' c).mp cb
      obtain ⟨q,γ,qx,qb,qγ,cγ⟩:=(sup c').mp cb'
      exact ⟨e.map q,e.map γ,e.mem.mpr qx,(en q b' R).mp qb,(en q γ F).mp qγ,
        cγ.elim (fun eq=>.inl (congrArg e.map eq)) (fun lt=>.inr (e.mem.mpr lt))⟩
    · rintro ⟨q,γ,qx,qb,qγ,cγ⟩
      obtain ⟨q',qx',rfl⟩:=(e.full X q).mp qx
      obtain ⟨γ',γo,rfl⟩:=(e.full α γ).mp (fn.output_mem_of_pairMember qγ)
      have h (c':N.Domain) (eq:M.mem (e.map c') (e.map γ')∨e.map c'=e.map γ'):M.mem (e.map c') (e.map β'):=by
        exact e.mem.mpr ((sup c').mpr ⟨q',γ',qx',(en q' b' R).mpr qb,(en q' γ' F).mpr qγ,
          eq.elim (fun z=>.inr (e.mem.mp z)) (fun z=>.inl (e.inj z))⟩)
      rcases cγ with rfl|lt
      · exact h γ' (.inr rfl)
      · obtain ⟨v,vg,rfl⟩:=(e.full γ' c).mp lt
        exact h v (.inl (e.mem.mpr vg))

theorem pruned_child_index_image {U G a q i:N.Domain} (idx:ChildIndex W U G a q i):
    ChildIndex Z (e.map U) (e.map G) (e.map a) (e.map q) (e.map i):=by
  obtain ⟨X,R,α,F,ch,qi⟩:=idx
  exact ⟨e.map X,e.map R,e.map α,e.map F,pruned_child_chart_image Z W e ch,
    (bool_entry_image Z W e).mp qi⟩

/-- A full actual prefix chart on the surrounding ordinal addresses.
This fixes the very same parent, child, and initial ordering. -/
theorem pruned_initial_segment_image {κ U G a d h:N.Domain}
    (oκ:M.IsOrdinal (e.map κ)) (uκ:M.MemberSubset (e.map U) (e.map κ))
    (hf:N.IsSetFunctionFromTo I h d U)
    (hr:∀i q,Rd_entry_d i q h↔N.mem i d∧ChildIndex W U G a q i):
    ∀i q,Rd_entry_d i q (e.map h)↔M.mem i (e.map d)∧ChildIndex Z (e.map U) (e.map G) (e.map a) q i:=by
  intro i q
  constructor
  · intro iq
    obtain ⟨i',q',iq',rfl,rfl⟩:=image_entry_pull_l k Z.1 e.map e.inj e.full iq
    exact ⟨e.mem.mpr ((hr i' q').mp iq').1,pruned_child_index_image Z W e ((hr i' q').mp iq').2⟩
  · rintro ⟨id,ci⟩
    obtain ⟨i',id',rfl⟩:=(e.full d i).mp id
    obtain ⟨q',_,iq'⟩:=hf.2.2 i' id'
    have ci':=pruned_child_index_image Z W e ((hr i' q').mp iq').2
    have eq: e.map q'=q:=(child_index_laws Z oκ uκ ci' ci).1.mpr rfl
    exact eq ▸ (bool_entry_image Z W e).mp iq'

#print axioms pruned_child_chart_image
#print axioms pruned_initial_segment_image
end UltimateL.RouteCol
