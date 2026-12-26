import UltimateL_WoodinGHOrdinalGameProjection

/-! Nested hidden states on a guided run form one actual infinite
witness. This is a graph constructed internally in ZF, not a choice of
one branch for each play. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhGuidedLabel / ghGuidedLabel_m (N s r) in M :=
  ⟪∃ z ∈ N, kpair0_sat_l(z,s,r)⟫

variable {w α R H P V F B x y s t r u n m : M.Domain}
variable (A : GhOrdinalArena Z w α R H P V F B)
variable (G : GhSafetySolution (M:=M) A.W α A.E)
variable (U : GhFirstGuide Z A G)

theorem gh_guide_lengths (carry : GhGuidedLabel (M:=M) U.N s r) :
    (∃ n, M.mem n w ∧ Fn0_d n α s) ∧
    ∃ k, M.mem k w ∧ ∃ t, Rd_entry_d s t A.C ∧ Fn0_d k w t ∧ Fn0_d k A.lift.p r ∧
      ∃ q, M.mem q A.lift.S ∧ Fn0_d k A.lift.D q ∧ Td_zip_d t r q := by
  obtain ⟨z,zn,zr⟩ := carry
  have node := gh_guide_node Z A G U zn zr
  obtain ⟨_,k,kw,t,st,tf,rf,more⟩ := node
  obtain ⟨n,nw,_,_,fs,_⟩ := A.read s t st
  exact ⟨⟨n,nw,fs⟩,k,kw,t,st,tf,rf,more⟩

theorem gh_guide_same_label (nw : M.mem n w) (fs : Fn0_d n α s)
    (a : GhGuidedLabel (M:=M) U.N s r) (b : GhGuidedLabel (M:=M) U.N s u) : r = u := by
  obtain ⟨z,zn,zr⟩ := a
  obtain ⟨v,vn,vu⟩ := b
  obtain rfl := gh_guide_unique Z A G U n nw s fs z v ⟨zn,r,zr⟩ ⟨vn,u,vu⟩
  exact (J.injective zr vu).2

set_option maxHeartbeats 1300000 in
theorem gh_guide_nested :
    ∀ m, M.mem m w → ∀ t u, Fn0_d m α t → GhGuidedLabel (M:=M) U.N t u →
      ∀ s r, M.MemberSubset s t → GhGuidedLabel (M:=M) U.N s r → M.MemberSubset r u := by
  let N := U.N
  have sizes {s t n m : M.Domain} (fs : Fn0_d n α s) (ft : Fn0_d m α t)
      (st : M.MemberSubset s t) : M.MemberSubset n m := by
    intro i hn
    obtain ⟨a,_,p,pr,ps⟩ := fs.2.1 i hn
    exact (ft.bound_l (show Rd_entry_d i a t from ⟨p,pr,st p ps⟩)).1
  have same {s t r u n : M.Domain} (nw : M.mem n w) (fs : Fn0_d n α s) (ft : Fn0_d n α t)
      (st : M.MemberSubset s t) (c : GhGuidedLabel (M:=M) N s r) (d : GhGuidedLabel (M:=M) N t u) :
      M.MemberSubset r u := by
    obtain rfl := gh_game_same_prefix Z ft fs ft st (fun _ h => h)
    obtain rfl := gh_guide_same_label Z A G U nw fs c d
    exact fun _ h => h
  apply A.real.1.induction (fun m => ∀ t u, Fn0_d m α t → GhGuidedLabel (M:=M) N t u →
    ∀ s r, M.MemberSubset s t → GhGuidedLabel (M:=M) N s r → M.MemberSubset r u)
  · obtainₛ B',law := ⟪m ∈ w | ∀ t u, Fn0_d(m,α,t) → GhGuidedLabel(N,t,u) →
      ∀ s r, s ⊆ t → GhGuidedLabel(N,s,r) → r ⊆ u⟫
    exact ⟨B',law⟩
  · intro m empty t u ft d s r st c
    obtain ⟨⟨n,nw,fs⟩,_⟩ := gh_guide_lengths Z A G U c
    obtain rfl := Z.1.eq_of_same_members n m fun i =>
      ⟨sizes fs ft st i,fun im => (empty i im).elim⟩
    exact same nw fs ft st c d
  · intro l lw ih m succ t u ft d s r st c
    obtain ⟨⟨n,nw,fs⟩,_⟩ := gh_guide_lengths Z A G U c
    have nm := sizes fs ft st
    by_cases eq : n = m
    · subst m
      exact same nw fs ft st c d
    have nl : M.MemberSubset n l := by
      intro i hi
      rcases (succ i).mp (nm i hi) with il|il
      · exact il
      obtain rfl := Z.1.eq_of_same_members _ _ il
      refine (eq (Z.1.eq_of_same_members _ _ fun j => ⟨nm j,?_⟩)).elim
      intro jm
      rcases (succ j).mp jm with ji|ji
      · exact ((A.real.1.isOrdinal K).mem nw).transitive i hi j ji
      · exact (Z.1.eq_of_same_members _ _ ji).symm ▸ hi
    obtain ⟨z,zn,zu⟩ := d
    obtain ⟨v,b,a,⟨bn,c',bc⟩,fv,vt,edge,_⟩ := gh_guide_previous Z A G U ⟨zn,u,zu⟩ ft succ
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,node,node',_,_,_,_,sub,_⟩ :=
      (A.edge b a z).mp (U.policy.good b a z edge).2.1
    obtain ⟨rfl,rfl⟩ := J.injective bc node.1
    obtain ⟨rfl,rfl⟩ := J.injective zu node'.1
    have sv := gh_game_prefix_sub Z ft fs fv st vt nl
    exact fun i ir => sub i (ih v c' fv ⟨b,bn,bc⟩ s r sv c i ir)

theorem gh_guide_comparable (xf : Fn0_d w α x)
    (sx : M.MemberSubset s x) (tx : M.MemberSubset t x)
    (c : GhGuidedLabel (M:=M) U.N s r) (d : GhGuidedLabel (M:=M) U.N t u) :
    M.MemberSubset r u ∨ M.MemberSubset u r := by
  obtain ⟨⟨n,nw,fs⟩,_⟩ := gh_guide_lengths Z A G U c
  obtain ⟨⟨m,mw,ft⟩,_⟩ := gh_guide_lengths Z A G U d
  have ow := A.real.1.isOrdinal K
  rcases ow.compare_eq_l Z.1 nw mw with rfl|nm|mn
  · obtain rfl := gh_game_same_prefix Z xf fs ft sx tx
    obtain rfl := gh_guide_same_label Z A G U nw fs c d
    exact .inl (fun _ h => h)
  · exact .inl (gh_guide_nested Z A G U m mw t u ft d s r
      (gh_game_prefix_sub Z xf fs ft sx tx ((ow.mem mw).transitive.memberSubset nm)) c)
  · exact .inr (gh_guide_nested Z A G U n nw s r fs c t u
      (gh_game_prefix_sub Z xf ft fs tx sx ((ow.mem nw).transitive.memberSubset mn)) d)


set_option maxHeartbeats 1800000 in
theorem gh_guide_tree_projection (xf : Fn0_d w α x) (xy : Rd_entry_d x y F)
    (along : ∀ n, M.mem n w → ∃ s z, Fn0_d n α s ∧ M.MemberSubset s x ∧ GhLocated (M:=M) U.N s z) :
    Tp_projection_d J w w A.lift.D A.lift.H A.lift.S y := by
  let p := A.lift.p
  let N := U.N
  have xp := (A.cont.1.bound_l xy).1
  have yr := (A.cont.1.bound_l xy).2
  have yf := fn0_of_function_l K ((A.real.2 y).mp yr)
  have total i (iw : M.mem i w) :
      ∃ s r k t q, M.MemberSubset s x ∧ GhGuidedLabel (M:=M) N s r ∧ M.MemberSubset i k ∧
        Fn0_d k p r ∧ Fn0_d k w t ∧ M.MemberSubset t y ∧ M.mem q A.lift.S ∧
        Fn0_d k A.lift.D q ∧ Td_zip_d t r q := by
    obtain ⟨s,t,k,sx,st,tf,ik⟩ := gh_ordinal_schedule_cofinal Z A.real A.hist A.plays A.cont.1
      A.schedule A.read xy (A.cont.2 x xp y yr xy) i iw
    obtain ⟨n,nw,_,_,fs,_,_,known,_⟩ := A.read s t st
    obtain ⟨v,z,fv,vx,zn,r,zr⟩ := along n nw
    obtain rfl := gh_game_same_prefix Z xf fs fv sx vx
    have label : GhGuidedLabel (M:=M) N s r := ⟨z,zn,zr⟩
    obtain ⟨_,l,_,u,su,uf,rf,q,qs,qf,zip⟩ := gh_guide_lengths Z A G U label
    obtain rfl := (fn0_function_l K A.schedule).1.2 _ _ _ st su
    obtain rfl := gh_ordinal_game_length Z tf uf
    exact ⟨s,r,k,t,q,sx,label,ik,rf,tf,known x y xy sx,qs,qf,zip⟩
  obtainₛ (point) b,bf,read := ⟪i ∈ w ↦ a ∈ p | ∃ s r, s ⊆ x ∧ GhGuidedLabel(N,s,r) ∧
    rd_entry0_sat_l(i,a,r)⟫ using J
  case value =>
    intro i iw
    obtain ⟨j,succ,jw⟩ := A.real.1.1.2 i iw
    obtain ⟨s,r,_,_,_,sx,label,jk,rf,_⟩ := total j jw
    obtain ⟨a,ap,ia⟩ := rf.2.1 i (jk i succ.predecessor_mem)
    refine ⟨a,ap,⟨s,r,sx,label,ia⟩,?_⟩
    rintro a' ⟨s',r',sx',label',ia'⟩
    rcases gh_guide_comparable Z A G U xf sx sx' label label' with rr'|rr'
    · obtain ⟨_,_,_,_,_,_,rf',_⟩ := gh_guide_lengths Z A G U label'
      obtain ⟨v,pr,vr⟩ := ia
      exact (fn0_function_l K rf').1.2 i a a' ⟨v,pr,rr' v vr⟩ ia'
    · obtain ⟨v,pr,vr⟩ := ia'
      exact (fn0_function_l K rf).1.2 i a a' ia ⟨v,pr,rr' v vr⟩
  have bf' := fn0_of_function_l K bf
  obtain ⟨q,qf,zip⟩ := td_zip_exists_l Z A.lift.prod yf bf'
  refine (tp_zip_branch_l Z A.lift.prod yf).mpr ⟨b,q,bf',qf,zip,?_⟩
  intro v vh vq
  obtain ⟨i,iw,fv⟩ := (A.lift.space v).mp vh
  obtain ⟨s,r,k,t,u,sx,label,ik,rf,tf,ty,us,uf,uz⟩ := total i iw
  have rb : M.MemberSubset r b := by
    intro d dr
    obtain ⟨j,jk,a,_,pr⟩ := rf.1 d dr
    obtain ⟨_,l,lw,_,_,_,fr,_⟩ := gh_guide_lengths Z A G U label
    obtain rfl := gh_ordinal_game_length Z rf fr
    have jw := A.real.1.transitive K k lw j jk
    obtain ⟨p',pr',pb⟩ := (read j a).mpr ⟨jw,s,r,sx,label,d,pr,dr⟩
    exact J.unique pr' pr ▸ pb
  have uq := (Td_zip_d.subset_l Z tf rf uf uz zip).mpr ⟨ty,rb⟩
  exact A.lift.tree.2 u us v vh (gh_game_prefix_sub Z qf (fn0_of_function_l K fv) uf vq uq ik)

theorem gh_ordinal_first_wins (safe : ¬ ∃ i, Rd_entry_d A.o i G.D) :
    ∃ σ, Fn0_d H α σ ∧ ∀ x, Fn0_d w α x → Gm_follows_d J true w σ x →
      ∃ y, M.mem y B ∧ Rd_entry_d x y F := by
  obtain ⟨U⟩ := gh_first_guide Z A G safe
  obtain ⟨σ,sf,read⟩ := gh_first_table Z A G U
  refine ⟨σ,sf,?_⟩
  intro x xf follows
  obtain ⟨y,yr,xy⟩ := A.cont.1.2.1 x ((A.plays x).mpr (fn0_function_l K xf))
  have pos := gh_guide_tree_projection Z A G U xf xy (gh_guide_along Z A G U sf read xf follows)
  exact ⟨y,A.lift.sound y (fn0_of_function_l K ((A.real.2 y).mp yr)) pos,xy⟩

#print axioms gh_guide_nested
#print axioms gh_guide_tree_projection
#print axioms gh_ordinal_first_wins
end UltimateL.Intro.RankMarker
