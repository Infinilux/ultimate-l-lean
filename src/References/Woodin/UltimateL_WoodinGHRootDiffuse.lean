import UltimateL_WoodinGHLabelLift

/-! # Diffuseness of the actual finite measures of the complement

At a nonempty level, the first quotient digit already determines the
rank assigned to the empty node. For a nonempty positive tree that
node occurs in every such section. A tail club moves its rank past
any prescribed value, ruling out a measure-one singleton. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω κ P Q T F l s a c A t p e I C L D G : M.Domain}
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal J κ)
    (index : Fseq_space_d J ω ω I) (tab : Fn0_d I C F)
    (rows : ∀ s n U, M.mem n ω → Fn0_d n ω s → Rd_entry_d s U F →
      ∃ X, Rq_words_d n P X ∧ Maximal_d (ℳ := M) X U ∧ Cc_d ω X U)

theorem gh_empty_word (empty : ∀ i, ¬ M.mem i e) (P : M.Domain) : Fn0_d e P e :=
  ⟨fun i hi => (empty i hi).elim,fun i hi => (empty i hi).elim,fun i hi => (empty i hi).elim⟩

include index tab rows in
theorem gh_same_root (empty : ∀ i, ¬ M.mem i e) (ew : M.mem e ω)
    (el : M.mem e l) (sf : Fn0_d l ω s) (ea : M.mem e A)
    (left : GhEncoding (M := M) ω P κ F p l s A a t)
    (right : GhEncoding (M := M) ω P κ F p l s A c t) :
    ∃ b, Rd_entry_d e b a ∧ Rd_entry_d e b c := by
  have ef := gh_empty_word empty ω
  have es : M.MemberSubset e s := fun i h => (empty i h).elim
  obtain ⟨U,_,eu⟩ := tab.2.1 e ((index e).mpr ⟨e,ew,fn0_function_l K ef⟩)
  obtain ⟨X,xs,ultra,_⟩ := rows e e U ew ef eu
  obtain ⟨d,_,ed⟩ := left.1.2.1 e el
  obtain ⟨f,pf,fd⟩ := gh_encoding_at Z tab left sf ef es eu ed
  obtain ⟨g,pg,gd⟩ := gh_encoding_at Z tab right sf ef es eu ed
  obtain ⟨B,bu,agree⟩ := gh_label_agree Z fd gd
  obtain ⟨v,vb⟩ := ultra.2.1 B bu
  have vf := (xs v).mp (ultra.1.1 B bu v vb)
  obtain rfl := Z.1.eq_of_same_members v e (fun i => ⟨fun iv => by
    obtain ⟨j,je,_⟩ := vf.1 i iv
    exact (empty j je).elim,fun ie => (empty i ie).elim⟩)
  obtain ⟨b,_,bf,bg⟩ := agree v vb
  exact ⟨b,(((pf v vf b).mp bf).resolve_right (fun h => h.1 ea)).2,
    (((pg v vf b).mp bg).resolve_right (fun h => h.1 ea)).2⟩

/-- Any actual graph solution has a point in its real code. The seed
contains the unordered pair of parameters, giving a membership edge. -/
theorem gh_selected_nonempty {R f g x E V : M.Domain} (real : Baire_d J ω R)
    (sol : GhSelectedCode (M := M) ω R f g x E V) :
    ∃ y, Fn0_d ω ω y ∧ M.mem y E := by
  obtain ⟨sub,read,Y,h,A,S,wf,edges,_,⟨a,_,tc⟩,_,sy,_⟩ := sol
  have ay := wf.transitive S sy a tc.2.1
  obtain ⟨b,_,ba⟩ := wf.onto a ay
  obtain ⟨c,_,cs⟩ := wf.onto S sy
  obtain ⟨_,_,y,_,ye⟩ := (read b c).mp ((edges b c a S ba cs).mpr tc.2.1)
  exact ⟨y,fn0_of_function_l K ((real.2 y).mp (sub y ye)),ye⟩

include hw wk reg index tab rows in
theorem gh_diffuse_row {U : M.Domain} (space : Fseq_space_d J ω Q G)
    (tree : Tree_d G T) (active : ∃ q, M.mem q T)
    (sources : ∀ s X, Rd_entry_d s X L ↔ M.mem s I ∧ GhSourceOf (M := M) ω P Q T κ s X)
    (maps : ∀ s f, Rd_entry_d s f D ↔ M.mem s I ∧ GhMapOf (M := M) ω P Q T κ F p s f)
    (assign : GhAssignments Z ω κ p I L D) (sf : Fn0_d l ω s) (ne : ∃ i, M.mem i l)
    (row : GhClubRow (M := M) ω κ p L D s U) : Ed_nonprincipal_d (M := M) U := by
  obtain ⟨n,nw,X,f,Y,sn,sx,sg,ys,im⟩ := row
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K sn).2.1
  obtain ⟨_,m,_,sm,A,R,h⟩ := (sources s X).mp sx
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K sm).2.1
  obtain ⟨_,j,_,sj,B,S,V,k,enc⟩ := (maps s f).mp sg
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K sj).2.1
  obtain ⟨rfl,rfl,rfl⟩ := gh_stage_unique Z h k
  obtain ⟨e,empty,ew⟩ := hw.1.1
  have el := ((hw.isOrdinal K).mem nw).empty_mem_of_nonempty K ne empty
  obtain ⟨q,qt⟩ := active
  have sub (y : M.Domain) : M.MemberSubset e y := fun i hi => (empty i hi).elim
  have ef := gh_empty_word empty
  have et := tree.2 q qt e ((space e).mpr ⟨e,ew,fn0_function_l K (ef Q)⟩) (sub q)
  have ea : M.mem e A := (h.1 e).mpr ⟨e,el,ef P,e,ef ω,sub s,e,et,ef Q,fun i u =>
    ⟨fun r => (empty i ((ef Q).bound_l r).1).elim,fun r =>
      r.elim fun _ h' => h'.elim fun _ h'' => (empty i ((ef ω).bound_l h''.1).1).elim⟩⟩
  have ff := assign.values s l X f Y nw sf sx sg ys
  intro b Z₀ sing zu
  obtain ⟨_,H,hH,hit⟩ := (im Z₀).mp zu
  have value a (ax : M.mem a X) (ah : GhInside a H) : GhEncoding ω P κ F p l s A a b := by
    obtain ⟨u,_,au⟩ := ff.2.1 a ax
    exact (sing u).mp (hit a ax ah u au) ▸ ((gh_encoder_read Z enc).mp au).2
  obtain ⟨a,ax,ah⟩ := assign.rich s X sx H hH
  have af := ((h.2.2 a).mp ax).1
  obtain ⟨z,zk,ez⟩ := af.2.1 e ea
  obtain ⟨Y',hy,tail⟩ := oc_tail_club_l K reg.isLimitOrdinal zk
  obtain ⟨E,he,both⟩ := oc_inter_club_l J Z hw wk reg hH hy
  obtain ⟨c,cx,ce⟩ := assign.rich s X sx E he
  obtain ⟨r,er,cr⟩ := gh_same_root Z index tab rows empty ew el sf ea (value a ax ah)
    (value c cx (ce.mono fun y h' => ((both y).mp h').1))
  obtain rfl := (fn0_function_l K af).1.2 _ _ _ ez er
  exact KP.mem_irrefl_d K z (((tail z).mp (((both z).mp (ce e z cr)).2)).2)

#print axioms gh_empty_word
#print axioms gh_same_root
#print axioms gh_selected_nonempty
#print axioms gh_diffuse_row
end UltimateL.Intro.RankMarker
