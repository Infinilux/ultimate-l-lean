import UltimateL_WoodinGHMartinNestedRealMap
import UltimateL_WoodinGHMartinActualLanes

/-! The single safe embedding for Claim 3 has an exact image partition:
a target run belongs to its range iff the parent of its first exit from
the larger neighborhood already belonged to the smaller one. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I e k l D D' Q F π : M.Domain}

theorem gh_martin_nested_preimage {y n t s c d : M.Domain} (real : Baire_d J w R)
    (sub : M.MemberSubset D D') (table : Fn0_d D Q F)
    (row : ∀ s h, Rd_entry_d s h F → GhMSShiftAt Z w D D' s h)
    (closed : ∀ p l u, M.mem p D → M.mem l w → Fn0_d l w u → M.MemberSubset u p → M.mem u D)
    (yf : Fn0_d w w y) (ex : GhMartinFirstExit (M:=M) w D' y n t s c d) (old : M.mem s D) :
    ∃ x, M.mem x R ∧ GhMSNestedPlay (M:=M) w D D' F x y := by
  have hw := real.1
  have fy := fn0_function_l K yf
  have oldcut : GhMartinFirstExit (M:=M) w D y n t s c d := by
    refine ⟨ex.kw,ex.tw,ex.successor,ex.previous,ex.previous_prefix,old,ex.child,ex.child_prefix,
      fun h => ex.child_missing (sub _ h),ex.digit,?_⟩
    intro j u jt uf uy
    have jn : M.MemberSubset j n := ((ex.successor j).mp jt).elim
      (fun p => ((hw.isOrdinal K).mem ex.kw).transitive.memberSubset p)
      (fun h => (Z.1.eq_of_same_members j n h) ▸ fun _ => id)
    exact closed s j u old (hw.transitive K t ex.tw j jt) uf
      (ds_prefix_mono_l J (fn0_function_l K uf) (fn0_function_l K ex.previous).1
        ((ds_restrict_iff_l J (fn0_function_l K uf) fy.1).mpr uy)
        ((ds_restrict_iff_l J (fn0_function_l K ex.previous) fy.1).mpr ex.previous_prefix) jn)
  obtain ⟨h,_,sh⟩ := table.2.1 s old
  obtain ⟨n',_,t',_,sfn,tn',C,C',left,right,shift⟩ := row s h sh
  obtain rfl := ex.previous.domain_eq_l Z.1 sfn
  obtain rfl := ex.successor.eq Z.1 tn'
  obtain ⟨a,ac,ad⟩ := shift.1.2 d (ex.allowed Z yf right)
  obtain ⟨x,v,xf,old',back⟩ := oldcut.reroute Z hw yf left ac
  refine ⟨x,(real.2 x).mpr (fn0_function_l K xf),n,t,s,v,a,h,d,c,gh_martin_cut_code.mpr old',sh,ad,?_,
    gh_martin_cut_code.mpr ex⟩
  obtain ⟨p,pnd,pc⟩ := ex.digit
  have nd : Rd_entry_d n d y := ⟨p,pnd,ex.child_prefix p pc⟩
  intro i b
  constructor
  · intro ib
    have iw := (yf.bound_l ib).1
    refine ⟨iw,?_⟩
    by_cases eq : i=n
    · exact .inl ⟨eq,fy.1.2 n b d (eq ▸ ib) nd⟩
    · exact .inr ⟨eq,(back i b).mpr ⟨iw,.inr ⟨eq,ib⟩⟩⟩
  · rintro ⟨_,⟨rfl,rfl⟩|⟨ne,ib⟩⟩
    · exact nd
    · exact (((back i b).mp ib).2.resolve_left (fun p => ne p.1)).2


include Z in
/-- Any fixed prefix in the larger domain along an image run already
lies in the old domain, and is literally unchanged in the source run. -/
theorem gh_martin_nested_fixed_word {x y n v : M.Domain} (hw : M.IsOmega w)
    (closed' : ∀ p l u, M.mem p D' → M.mem l w → Fn0_d l w u → M.MemberSubset u p → M.mem u D')
    (yf : Fn0_d w w y) (nf : Fn0_d n w v) (nw : M.mem n w) (vd : M.mem v D') (vy : M.MemberSubset v y)
    (p : GhMSNestedPlay (M:=M) w D D' F x y) : M.mem v D ∧ M.MemberSubset v x := by
  obtain ⟨k,t,s,c,a,_,d,u,old,_,_,change,new⟩ := p
  have in' := gh_martin_cut_code.mp new
  have out := gh_martin_cut_code.mp old
  have nc : M.mem n t := by
    rcases (hw.isOrdinal K).compare_eq_l Z.1 nw in'.tw with eq|nt|tn
    · subst n
      have eq' := ((ds_restrict_iff_l J (fn0_function_l K in'.child) (fn0_function_l K yf).1).mpr in'.child_prefix).eq Z.1
        ((ds_restrict_iff_l J (fn0_function_l K nf) (fn0_function_l K yf).1).mpr vy)
      exact (in'.child_missing (eq'.symm ▸ vd)).elim
    · exact nt
    · have ut := ds_prefix_mono_l J (fn0_function_l K in'.child) (fn0_function_l K nf).1
        ((ds_restrict_iff_l J (fn0_function_l K in'.child) (fn0_function_l K yf).1).mpr in'.child_prefix)
        ((ds_restrict_iff_l J (fn0_function_l K nf) (fn0_function_l K yf).1).mpr vy)
        (((hw.isOrdinal K).mem nw).transitive.memberSubset tn)
      exact (in'.child_missing (closed' v t u vd in'.tw in'.child ut)).elim
  have nk : M.MemberSubset n k := ((in'.successor n).mp nc).elim
    (fun h => ((hw.isOrdinal K).mem in'.kw).transitive.memberSubset h)
    (fun eq => (Z.1.eq_of_same_members n k eq) ▸ fun _ => id)
  have vx : M.MemberSubset v x := by
    intro q qv
    obtain ⟨i,iw,b,_,qb⟩ := nf.1 q qv
    have iy : Rd_entry_d i b y := ⟨q,qb,vy q qv⟩
    have ne : i≠k := fun h => KP.mem_irrefl_d K k (h ▸ nk i iw)
    obtain ⟨q',qb',qx⟩ := ((((change i b).mp iy).2).resolve_left (fun z => ne z.1)).2
    exact J.unique qb' qb ▸ qx
  exact ⟨out.earlier n v nc nf vx,vx⟩

/-- Data of the actual two-stem embedding used by the projection game. -/
structure GhMSNestedMap (w R I e k l D D' Q F π : M.Domain) : Prop where
  old : ∀ s, M.mem s D ↔ M.mem s I ∧ ∃ i, M.mem i k ∧ Rd_entry_d s i e
  new : ∀ s, M.mem s D' ↔ M.mem s I ∧ ∃ i, M.mem i l ∧ Rd_entry_d s i e
  oldFinite : Finite_d J w D
  newFinite : Finite_d J w D'
  oldWords : ∀ s, M.mem s D → ∃ n, M.mem n w ∧ Fn0_d n w s
  newWords : ∀ s, M.mem s D' → ∃ n, M.mem n w ∧ Fn0_d n w s
  oldRoot : ∀ n s, (∀ b, ¬ M.mem b n) → Fn0_d n w s → M.mem s D
  newRoot : ∀ n s, (∀ b, ¬ M.mem b n) → Fn0_d n w s → M.mem s D'
  oldClosed : ∀ p n u, M.mem p D → M.mem n w → Fn0_d n w u → M.MemberSubset u p → M.mem u D
  newClosed : ∀ p n u, M.mem p D' → M.mem n w → Fn0_d n w u → M.MemberSubset u p → M.mem u D'
  table : Fn0_d D Q F
  rows : ∀ s h, Rd_entry_d s h F → GhMSShiftAt Z w D D' s h
  inj : M.IsSetInjectionFromTo J π R R
  read : ∀ x y, Rd_entry_d x y π ↔ M.mem x R ∧ M.mem y R ∧ GhMSNestedPlay (M:=M) w D D' F x y
  exit_iff : ∀ y, M.mem y R → ∀ n t s c d, GhMartinFirstExit (M:=M) w D' y n t s c d →
    ((∃ x, Rd_entry_d x y π) ↔ M.mem s D)
  cylinder_iff : ∀ y, M.mem y R → ((∃ x, Rd_entry_d x y π) ↔
    ¬ ∃ v, M.mem v D' ∧ ¬ M.mem v D ∧ M.MemberSubset v y)

set_option maxHeartbeats 1700000 in
/-- The old and new domains, the shift table and the real embedding are
constructed for the two actual numbered stems. No oracle for deciding
membership in the embedding image or preimage selection is assumed. -/
theorem gh_martin_nested_partition (real : Baire_d J w R) (idx : Fseq_space_d J w w I)
    (enum : M.IsSetBijectionFromTo J e I w) (mono : GhMSNumberMonotone (M:=M) w e)
    (kw : M.mem k w) (pos : ∃ i, M.mem i k) (lw : M.mem l w) (kl : M.MemberSubset k l) :
    ∃ D D' Q F π, GhMSNestedMap Z w R I e k l D D' Q F π := by
  obtain ⟨D,_,_,_,_,_,_,_,_,_,_,_,_,data⟩ := gh_ms_actual_routing Z real idx enum mono kw pos
  obtain ⟨i,ik⟩ := pos
  obtain ⟨D',_,_,_,_,_,_,_,_,_,_,_,_,large⟩ := gh_ms_actual_routing Z real idx enum mono lw ⟨i,kl i ik⟩
  have dom' := large.domain
  have dd : M.MemberSubset D D' := by
    intro s sd
    obtain ⟨si,i,ik,addr⟩ := (data.domain s).mp sd
    exact (dom' s).mpr ⟨si,i,kl i ik,addr⟩
  obtain ⟨Q,F,table,row⟩ := gh_martin_nested_table Z real.1 idx enum.1 mono kw lw kl
    data.finite data.words data.domain dom'
  obtain ⟨π,inj,read⟩ := gh_martin_nested_real_map Z real.1 data.finite data.words data.root dd table row real
  have atExit {y n t s c d} (yr : M.mem y R) (ex : GhMartinFirstExit (M:=M) w D' y n t s c d) :
      (∃ x, Rd_entry_d x y π) ↔ M.mem s D := by
    have yf := fn0_of_function_l K ((real.2 y).mp yr)
    constructor
    · rintro ⟨x,xy⟩
      exact gh_martin_nested_image_parent Z real.1 yf ((read x y).mp xy).2.2 ex
    · intro sd
      obtain ⟨x,xr,p⟩ := gh_martin_nested_preimage Z real dd table row data.closed yf ex sd
      exact ⟨x,(read x y).mpr ⟨xr,yr,p⟩⟩
  refine ⟨D,D',Q,F,π,data.domain,dom',data.finite,large.finite,data.words,large.words,data.root,large.root,
    data.closed,large.closed,table,row,inj,read,fun _ yr _ _ _ _ _ => atExit yr,?_⟩
  intro y yr
  have yf := fn0_of_function_l K ((real.2 y).mp yr)
  constructor
  · rintro ⟨x,xy⟩ ⟨v,vd,notOld,vy⟩
    obtain ⟨n,nw,vf⟩ := large.words v vd
    exact notOld (gh_martin_nested_fixed_word Z real.1 large.closed yf vf nw vd vy ((read x y).mp xy).2.2).1
  · intro no
    obtain ⟨_,_,s,_,_,ex⟩ := gh_martin_first_exit Z real.1 large.finite large.words large.root yf
    exact (atExit yr ex).mpr (Classical.byContradiction fun ns => no ⟨s,ex.previous_fixed,ns,ex.previous_prefix⟩)

#print axioms gh_martin_nested_fixed_word
#print axioms gh_martin_nested_preimage
#print axioms gh_martin_nested_partition
end UltimateL.Intro.RankMarker
