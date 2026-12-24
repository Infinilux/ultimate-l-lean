import UltimateL_WoodinGHTraceOmegaCover

/-! Sequences of internally finite words are preserved. Pair addresses
within the two native omegas, pad missing letters upstairs, and recover
each word by its length and the recorded letters. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Pmax
open UltimateL.Sealing LargeCardinal Internal UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded
variable {N M : Structure.{0}} (W : N.Models ZF) (C : M.Models ZFC) (e : FullMap N M)
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R X Y B : N.Domain}

include C in
set_option maxHeartbeats 1300000 in
theorem gh_omega_closed_letters {F : M.Domain} {f g : N.Domain}
    (hw : N.IsOmega w) (idx : Kc_index_d I w f g)
    (closed : GhOmegaClosed e w X) (ne : ∃ d, N.mem d X)
    (space : Fseq_space_d I w X Y) (ff : Fn0_d (e.map w) (e.map Y) F) :
    ∃ G, Fn0_d w X G ∧ ∀ i j l t a, Rd_entry_d l i f → Rd_entry_d l j g →
      Rd_entry_d (e.map i) (e.map t) F → Rd_entry_d j a t → Rd_entry_d l a G := by
  have up := idx.image_l W Z e.map e.inj e.full hw
  let f' := e.map f
  let g' := e.map g
  let X' := e.map X
  let w' := e.map w
  obtainₛ U,un := ⟪w' ∪ X'⟫
  obtainₛ Q,_rel,law := ⟪l,a ∈ U | ∀ i j t b, rd_entry0_sat_l(l,i,f') →
    rd_entry0_sat_l(l,j,g') → rd_entry0_sat_l(i,t,F) → rd_entry0_sat_l(j,b,t) → a = b⟫ using J
  have im := image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  have total l (lw : M.mem l w') : ∃ a, M.mem a X' ∧ Rd_entry_d l a Q := by
    obtain ⟨i,iw,li⟩ := up.fst.2.1 l lw
    obtain ⟨j,_,lj⟩ := up.snd.2.1 l lw
    obtain ⟨t',ty,it⟩ := ff.2.1 i iw
    obtain ⟨t,tt,rfl⟩ := (e.full Y t').mp ty
    obtain ⟨n,_,tf⟩ := (space t).mp tt
    have ft := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full tf
    have ex : ∃ a, M.mem a X' ∧ ∀ b, Rd_entry_d j b (e.map t) → a = b := by
      by_cases jn : M.mem j (e.map n)
      · obtain ⟨a,ax,ja⟩ := ft.2.2 j jn
        exact ⟨a,ax,fun b jb => ft.1.2 _ _ _ ja jb⟩
      · obtain ⟨d,dx⟩ := ne
        exact ⟨e.map d,e.mem.mpr dx,fun _ jb => (jn (ft.input_mem_of_pairMember jb)).elim⟩
    obtain ⟨a,ax,same⟩ := ex
    refine ⟨a,ax,(law l a).mpr ⟨(un l).mpr (.inl lw),(un a).mpr (.inr ax),?_⟩⟩
    intro i' j' t' b li' lj' it' jb
    obtain rfl := (fn0_function_l K up.fst).1.2 _ _ _ li li'
    obtain rfl := (fn0_function_l K up.snd).1.2 _ _ _ lj lj'
    obtain rfl := (fn0_function_l K ff).1.2 _ _ _ it it'
    exact same b jb
  obtain ⟨D,df,pass⟩ := ZFC.uniformize_l J C total
  obtain ⟨G,gf,read⟩ := closed D (fn0_of_function_l K df)
  refine ⟨G,gf,?_⟩
  intro i j l t a li lj it ja
  obtain ⟨b,_,lb⟩ := gf.2.1 l (idx.fst.bound_l li).1
  have eq := ((law _ _).mp (pass _ _ (read l b lb))).2.2 _ _ _ _
    ((im l i f).mp li) ((im l j g).mp lj) it ((im j a t).mp ja)
  exact e.inj eq ▸ lb

set_predicate GhRecoveredWord / ghRecoveredWord_m (w X f g L G i t) in N using W.1 :=
  ⟪∃ n ∈ w, rd_entry0_sat_l(i,n,L) ∧ Fn0_d(n,X,t) ∧
    ∀ j a, rd_entry0_sat_l(j,a,t) → ∀ l, rd_entry0_sat_l(l,i,f) →
      rd_entry0_sat_l(l,j,g) → rd_entry0_sat_l(l,a,G)⟫

include C in
set_option maxHeartbeats 1600000 in
theorem gh_omega_closed_words (hw : N.IsOmega w) (nat : GhOmegaClosed e w w)
    (closed : GhOmegaClosed e w X) (ne : ∃ d, N.mem d X)
    (space : Fseq_space_d I w X Y) : GhOmegaClosed e w Y := by
  intro F ff
  obtainₛ U,un := ⟪Y ∪ w⟫
  obtainₛ T,_rel,law := ⟪t,n ∈ U | Fn0_d(n,X,t)⟫ using I
  have total t (ty : N.mem t Y) : ∃ n, N.mem n w ∧ Rd_entry_d t n T := by
    obtain ⟨n,nw,tf⟩ := (space t).mp ty
    exact ⟨n,nw,(law t n).mpr ⟨(un t).mpr (.inl ty),(un n).mpr (.inr nw),fn0_of_function_l k tf⟩⟩
  obtain ⟨L,lf,lens⟩ := gh_omega_closed_select W C e nat ff total
  obtain ⟨f,g,idx⟩ := kc_index_exists_l W hw
  obtain ⟨G,gf,letters⟩ := gh_omega_closed_letters W C e hw idx closed ne space ff
  have actual i (iw : N.mem i w) :
      ∃ t, N.mem t Y ∧ Rd_entry_d (e.map i) (e.map t) F ∧ GhRecoveredWord (N:=N) w X f g L G i t := by
    obtain ⟨v,vy,iv⟩ := ff.2.1 (e.map i) (e.mem.mpr iw)
    obtain ⟨t,ty,rfl⟩ := (e.full Y v).mp vy
    obtain ⟨n,nw,il⟩ := lf.2.1 i iw
    have tf := ((law t n).mp (lens i n t il iv)).2.2
    exact ⟨t,ty,iv,n,nw,il,tf,fun j a ja l li lj => letters i j l t a li lj iv ja⟩
  have uniq i (iw : N.mem i w) t u
      (ht : GhRecoveredWord (N:=N) w X f g L G i t)
      (hu : GhRecoveredWord (N:=N) w X f g L G i u) : t = u := by
    obtain ⟨n,nw,il,tf,read⟩ := ht
    obtain ⟨m,_,im,uf,read'⟩ := hu
    obtain rfl := (fn0_function_l k lf).1.2 _ _ _ il im
    apply (fn0_function_l k tf).1.1.eq_of_pairMember_iff W.1 (fn0_function_l k uf).1.1
    intro j a
    have agree b c (jb : Rd_entry_d j b t) (jc : Rd_entry_d j c u) : b = c := by
      have jw := hw.transitive k n nw j (tf.bound_l jb).1
      obtain ⟨l,code⟩ := oc_pair_exists_l I W ((hw.isOrdinal k).mem iw) ((hw.isOrdinal k).mem jw)
      obtain ⟨li,lj⟩ := (idx.read l i j).mpr ⟨iw,jw,code⟩
      exact (fn0_function_l k gf).1.2 _ _ _ (read j b jb l li lj) (read' j c jc l li lj)
    constructor
    · intro ja
      obtain ⟨c,_,jc⟩ := uf.2.1 j (tf.bound_l ja).1
      exact (agree a c ja jc).symm ▸ jc
    · intro ja
      obtain ⟨b,_,jb⟩ := tf.2.1 j (uf.bound_l ja).1
      exact agree b a jb ja ▸ jb
  obtainₛ (point) H,hf,read := ⟪i ∈ w ↦ t ∈ Y | GhRecoveredWord(w,X,f,g,L,G,i,t)⟫ using I
  case bound =>
    rintro i t _ ⟨n,nw,_,tf,_⟩
    exact (space t).mpr ⟨n,nw,fn0_function_l k tf⟩
  refine ⟨H,fn0_of_function_l k hf,?_⟩
  intro i t it
  obtain ⟨iw,ht⟩ := (read i t).mp it
  obtain ⟨u,_,iu,hu⟩ := actual i iw
  exact uniq i iw u t hu ht ▸ iu

#print axioms gh_omega_closed_words
end UltimateL.Intro.RankMarker
