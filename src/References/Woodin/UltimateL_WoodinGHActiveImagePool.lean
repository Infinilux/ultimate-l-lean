import UltimateL_WoodinGHWilsonTree

/-! A genuinely tree-local form of Wilson's argument. The catalog may
omit every measure except active pushforwards of *one* fine countably
complete sampler on countable sets. No catalog for all countably complete
ultrafilters on the alphabet is assumed. Even the initial default row at
each length is obtained from prefixes of one genuine branch. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R D U V W P Q T X Y S L G A B C I F E N n m i x y a b α β κ δ q u v f g h k r s d c : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ultra : Maximal_d (ℳ := M) D U) (cc : FilterZF.Cc_d w D U)
    (chart : Rq_ordinal_quotient_d Z D κ U G δ q)
    (xs : Rq_words_d n P X) (af : Fn0_d D X α) (left : Ed_push_d (M := M) D X U α V)
    (ys : Rq_words_d m P Y) (bf : Fn0_d D Y β) (right : Ed_push_d (M := M) D Y U β W)
variable {θ H t l z j o J₀ p K₀ : M.Domain}
    (nw : M.mem n w) (mw : M.mem m w) (suc : M.SuccessorOf m n)
    (idx : Fseq_space_d J w w I)
variable {M₀ J₁ J₂ T₀ U₀ σ η : M.Domain}
variable (au : M.mem A U) (sf : Fn0_d n w s) (op : M.IsOrdinal P)
variable (ne : ∃ c, M.mem c δ)

def GhActiveImage (w P Q T D U n V : M.Domain) : Prop :=
  ∃ X α s, Rq_words_d n P X ∧ Fn0_d D X α ∧ Ed_push_d (M := M) D X U α V ∧
    Fn0_d n w s ∧ GhActive (M := M) n P Q T s V

variable (plenty : ∀ n V, M.mem n w → GhActiveImage (M := M) w P Q T D U n V →
      ∃ B, M.mem B U ∧ ∀ S, M.mem S B → ∃ r, M.mem r S ∧ Rd_entry_d r V L)
include Z hw dc ultra cc plenty in
private theorem gh_active_base (path : GhPlayBranch (M := M) w P Q T x y) :
    ∃ A, M.mem A U ∧ ∀ S, M.mem S A → ∀ n, M.mem n w →
      ∃ V, GhPoolEntry (M := M) w P n V ∧ ∃ r, M.mem r S ∧ Rd_entry_d r V L := by
  obtainₛ C,un := ⟪w ∪ U⟫
  obtainₛ F,_rel,read := ⟪n,B ∈ C | ∀ S ∈ B, ∃ V, GhPoolEntry(w,P,n,V) ∧
    ∃ r ∈ S, rd_entry0_sat_l(r,V,L)⟫ using J
  have total n (nw : M.mem n w) : ∃ B, M.mem B U ∧ Rd_entry_d n B F := by
    obtain ⟨X,words⟩ := ZF.exists_functionSpace Z J n P
    have xs := (rq_words_l Z).mpr words
    obtain ⟨v,vff,cut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K path.2.1) nw
    obtain ⟨s,sff,cut',_⟩ := ds_prefix_l J Z hw (fn0_function_l K path.1) nw
    have vf := fn0_of_function_l K vff
    have sf := fn0_of_function_l K sff
    obtain ⟨α,af,fixed⟩ := fn0_constant_l K (A := D) ((xs v).mpr vf)
    obtain ⟨V,push,row⟩ := gh_push_row Z ultra cc xs af
    have active : GhActive (M := M) n P Q T s V := by
      apply gh_play_active Z ultra xs af push ultra.1.2.1
      intro S _ v' value
      obtain rfl := ((fixed S v').mp value).2
      exact path.2.2 n nw s _ sf
        ((ds_restrict_iff_l J sff (fn0_function_l K path.1).1).mp cut')
        vf ((ds_restrict_iff_l J vff (fn0_function_l K path.2.1).1).mp cut)
    obtain ⟨B,bu,hit⟩ := plenty n V nw ⟨X,α,s,xs,af,push,sf,active⟩
    exact ⟨B,bu,(read n B).mpr ⟨(un n).mpr (.inl nw),(un B).mpr (.inr bu),
      fun S sb => ⟨V,row,hit S sb⟩⟩⟩
  obtain ⟨f,ff,pick⟩ := dc_uniformize_l Z hw dc total
  obtain ⟨A,au,meet⟩ := gh_countable_meet Z ultra cc ff
  refine ⟨A,au,?_⟩
  intro S sa n nw
  obtain ⟨B,_,nb⟩ := ff.2.1 n nw
  exact ((read n B).mp (pick n B nb)).2.2 S (meet S sa n B nb)

include Z hw ultra cc chart op ne plenty in
set_option maxHeartbeats 2400000 in
private theorem gh_active_step (hf : Fn0_d D δ h)
    (round : GhRound (M := M) w D U P Q T κ θ I L q h) :
    ∃ k, Fn0_d D δ k ∧ GhRound (M := M) w D U P Q T κ θ I L q k ∧
      ∃ E, M.mem E U ∧ ∀ S, M.mem S E → Rq_point_d δ k h S := by
  obtain ⟨n,nw,s,X,α,V,sf,xs,af,left,A,au,live⟩ := round
  obtain ⟨m,suc,mw⟩ := hw.1.2 n nw
  obtain ⟨Y,space⟩ := ZF.exists_functionSpace Z J m P
  have ys := (rq_words_l Z).mpr space
  obtain ⟨t,B,tf,bu,ready⟩ := gh_play_real Z hw ultra cc nw suc au sf live
  obtain ⟨β,bf,along,move⟩ := gh_play_word Z hw ultra xs af ys nw suc bu op ready
  obtain ⟨W,right,uw⟩ := ed_push_measure_l Z ultra bf
  have row : GhPoolEntry (M := M) w P m W := ⟨Y,ys,uw,gh_push_cc Z right bf cc⟩
  have proj := gh_play_projects Z ultra xs af left ys bf right (fun i hi => (suc i).mpr (.inl hi)) along
  have active : GhActive (M := M) m P Q T t W := by
    apply gh_play_active Z ultra ys bf right bu
    intro S sb u su
    obtain ⟨x,y,⟨_,_,_,_,_,pos,_⟩,tx,uy⟩ := move S sb u su
    exact pos.1.2.2 m mw t u tf tx ((ys u).mp (bf.bound_l su).2) uy
  obtain ⟨C,cu,codes⟩ := plenty m W mw ⟨Y,β,t,ys,bf,right,tf,active⟩
  obtain ⟨E,eu,eb,ec⟩ := ultra.1.2.2.2 B C bu cu
  have sub := ultra.1.1 E eu
  obtain ⟨k,kf,pick⟩ := gh_local_choice Z chart ne sub (h := h) (n := m) (s := t) (V := W)
    (α := β) (w := w) (P := P) (Q := Q) (T := T) (θ := θ) (I := I) (L := L) (by
      intro S se
      obtain ⟨u,_,su⟩ := bf.2.1 S (sub S se)
      obtain ⟨x,y,choice,tx,uy⟩ := move S (eb S se) u su
      exact gh_local_next Z hw ultra chart xs af ys bf right nw mw suc ne along proj row tf active
        (codes S (ec S se)) choice hf tx su uy)
  refine ⟨k,kf,⟨m,mw,t,Y,β,W,tf,ys,bf,right,E,eu,fun S se => (pick S se).1⟩,E,eu,?_⟩
  intro S se
  obtain ⟨c,cd,sc⟩ := kf.2.1 S (sub S se)
  obtain ⟨d,dd,sd⟩ := hf.2.1 S (sub S se)
  exact ⟨c,cd,d,dd,sc,sd,(pick S se).2 c d sc sd⟩

include Z hw dc ultra cc chart op ne plenty in
set_option maxHeartbeats 1800000 in
private theorem gh_active_no_round (hf : Fn0_d D δ h)
    (round : GhRound (M := M) w D U P Q T κ θ I L q h) : False := by
  obtain ⟨G',δ',q',ch⟩ := rq_ordinal_quotient_l Z hw dc chart.ordinal ne ultra cc
  obtainₛ B,read := ⟪i ∈ δ' | ∃ f, rd_entry0_sat_l(f,i,q') ∧
    GhRound(w,D,U,P,Q,T,κ,θ,I,L,q,f)⟫
  obtain ⟨a,ad,ha⟩ := ch.function.2.2 h ((ch.space h).mpr (fn0_function_l K hf))
  obtain ⟨b,bb,least⟩ := KP.mem_minimal_exists_d K ⟨a,(read a).mpr ⟨ad,h,ha,round⟩⟩
  obtain ⟨_,f,fb,play⟩ := (read b).mp bb
  have ff := fn0_of_function_l K ((ch.space f).mp (ch.function.input_mem_of_pairMember fb))
  obtain ⟨k,kf,next,below⟩ := gh_active_step Z hw ultra cc chart op ne plenty ff play
  obtain ⟨c,cd,kc⟩ := ch.function.2.2 k ((ch.space k).mpr (fn0_function_l K kf))
  exact least c ((read c).mpr ⟨cd,k,kc,next⟩) ((ch.read k f c b kc fb).2.mpr below)

variable (fg : M.IsSetFunction J L)
    (counted : ∃ B, M.mem B U ∧ ∀ S, M.mem S B →
      ∃ f, Fn0_d w S f ∧ M.IsSetSurjectiveOnto J f w S)
    (bad : ∀ E, GhCountedPool (M := M) w E → ∃ x y, GhPlayBranch (M := M) w P Q T x y ∧
      GhRanksForPool Z w P Q T x E κ θ)

include Z hw dc ultra cc chart idx ne plenty fg counted bad in
set_option maxHeartbeats 2600000 in
private theorem gh_active_start :
    ∃ h, Fn0_d D δ h ∧ GhRound (M := M) w D U P Q T κ θ I L q h := by
  obtain ⟨z,zero,zw⟩ := hw.1.1
  have empty : GhCountedPool (M := M) w z := by
    refine ⟨z,gh_empty_word zero w,?_⟩
    rintro V W i ⟨d,_,dz⟩
    exact (zero d dz).elim
  obtain ⟨_,_,branch,_⟩ := bad z empty
  obtain ⟨X,space⟩ := ZF.exists_functionSpace Z J z P
  have xs := (rq_words_l Z).mpr space
  obtain ⟨α,af,value⟩ := fn0_constant_l K (A := D) ((xs z).mpr (gh_empty_word zero P))
  obtain ⟨V,left,root⟩ := gh_push_row Z ultra cc xs af
  obtain ⟨A,au,base⟩ := gh_active_base Z hw dc ultra cc plenty branch
  obtain ⟨B,bu,small⟩ := counted
  obtain ⟨C,cu,ca,cb⟩ := ultra.1.2.2.2 A B au bu
  have sub := ultra.1.1 C cu
  have start S (sc : M.mem S C) : ∃ c, M.mem c δ ∧
      (∀ d, Rd_entry_d S d z → M.mem c d) ∧
      ∃ x y, GhLocalPlay (M := M) w P Q T κ θ I L S z z V α q c x y := by
    obtain ⟨E,image⟩ := gh_sample_image Z fg S
    have pool := gh_image_counted Z hw fg (small S (cb S sc)) image
    obtain ⟨x,y,path,ranks⟩ := bad E pool
    have all n (nw : M.mem n w) : ∃ W, M.mem W E ∧ GhPoolEntry (M := M) w P n W := by
      obtain ⟨W,row,code⟩ := base S (ca S sc) n nw
      exact ⟨W,(image W).mpr code,row⟩
    obtain ⟨a,pos⟩ := gh_position_root Z hw dc idx zero zw root path pool
      (fun r W rs rw => (image W).mpr ⟨r,rs,rw⟩) all ranks
    obtain ⟨c,cd,cost⟩ := gh_cost_exists Z chart xs af left ne a
    exact ⟨c,cd,fun _ ⟨d,_,dz⟩ => (zero d dz).elim,
      x,y,z,a,(value S z).mpr ⟨sub S sc,rfl⟩,pos,cost⟩
  obtain ⟨h,hf,pick⟩ := gh_local_choice Z chart ne sub start
  exact ⟨h,hf,z,zw,z,X,α,V,gh_empty_word zero w,xs,af,left,C,cu,fun S sc => (pick S sc).1⟩

include Z hw dc ultra cc idx op plenty fg counted bad in
set_option maxHeartbeats 1600000 in
private theorem gh_active_impossible (ok : M.IsOrdinal κ) (wk : M.mem w κ) : False := by
  obtain ⟨G,δ,q,chart⟩ := rq_ordinal_quotient_l Z hw dc ok ⟨w,wk⟩ ultra cc
  obtain ⟨f,ff,_⟩ := fn0_constant_l K (A := D) wk
  obtain ⟨c,cd,_⟩ := chart.function.2.2 f ((chart.space f).mpr (fn0_function_l K ff))
  obtain ⟨h,hf,round⟩ := gh_active_start Z hw dc ultra cc chart idx ⟨c,cd⟩ plenty fg counted bad
  exact gh_active_no_round Z hw dc ultra cc chart op ⟨c,cd⟩ plenty hf round

open UltimateL.Intro.WeakCollapse
variable (real : Baire_d J w R) (ad : AD_d J) (th : Theta J R θ)
    (pt : M.mem P θ) (pair : M.IsCartesianProduct J Q w P)
    (space : Fseq_space_d J w Q H)


/-- Choose a single sampling ultrafilter. A name is needed only for images
concentrated on a nonempty section of the *given* tree. The active images
may depend on the tree. This is not a code for all measures. -/
def GhActiveImageCatalog (w R P Q T : M.Domain) : Prop :=
  ∃ D U L, Maximal_d (ℳ := M) D U ∧ FilterZF.Cc_d w D U ∧ M.IsSetFunction J L ∧
    (∀ r, M.mem r R → ∃ B, M.mem B U ∧ ∀ S, M.mem S B → M.mem r S) ∧
    (∃ A, M.mem A U ∧ ∀ S, M.mem S A → ∃ f, Fn0_d w S f ∧ M.IsSetSurjectiveOnto J f w S) ∧
    ∀ n V, M.mem n w → GhActiveImage (M := M) w P Q T D U n V →
      ∃ r, M.mem r R ∧ Rd_entry_d r V L

include dc real ad th pt pair space in
set_option maxHeartbeats 2200000 in
theorem gh_tree_pool_of_active_images (cover : GhActiveImageCatalog Z w R P Q T) :
    ∃ E, GhGoodPool Z w P Q H T E := by
  obtain ⟨D,U,L,ultra,cc,fg,fine,counted,onto⟩ := cover
  obtain ⟨I,idx⟩ := ZF.fseq_space_exists_l J Z real.1 w
  have plenty n V (nw : M.mem n w) (row : GhActiveImage (M := M) w P Q T D U n V) :
      ∃ B, M.mem B U ∧ ∀ S, M.mem S B → ∃ r, M.mem r S ∧ Rd_entry_d r V L := by
    obtain ⟨r,rr,rv⟩ := onto n V nw row
    obtain ⟨B,bu,hit⟩ := fine r rr
    exact ⟨B,bu,fun S sb => ⟨r,hit S sb,rv⟩⟩
  obtain ⟨B,e,bt,_,inj⟩ := gh_packed_letters Z pair real th pt
  obtain ⟨ν,_,bv,wv,vt,_⟩ := gh_reflecting_ranks Z real th bt B
  obtain ⟨κ,vk,kt,reg,weak⟩ := gh_cofinal_weak Z real ad th ν vt
  have ok := reg.isCardinal.1
  have wk := ok.transitive ν vk w wv
  have bk := ok.transitive ν vk B bv
  apply Classical.byContradiction
  intro no
  refine gh_active_impossible Z real.1 dc ultra cc idx (th.1.mem pt) plenty fg
    counted (T := T) (Q := Q) (θ := θ) ?_ ok wk
  intro E pool
  have fail : ∃ x, Fn0_d w w x ∧ Tp_projection_d J w w Q H T x ∧
      ¬ ∃ N, GhPoolTower (M := M) w P Q T E x N := by
    apply Classical.byContradiction
    intro all
    exact no ⟨E,pool,fun x xf hit => Classical.byContradiction fun bad => all ⟨x,xf,hit,bad⟩⟩
  obtain ⟨x,xf,hit,bad⟩ := fail
  obtain ⟨y,path⟩ := gh_play_branch Z pair space xf hit
  exact ⟨x,y,path,gh_ranks_for_pool Z dc pair space real ad th pt bt inj wk bk kt reg weak xf pool bad⟩


include dc real ad th pt pair space in
theorem gh_tree_presented_of_active_images (cover : GhActiveImageCatalog Z w R P Q T)
    (sub : M.MemberSubset A R) (tree : Tree_d H T)
    (pass : ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q H T x ↔ M.mem x A)) :
    GhPresented Z w R θ A := by
  obtain ⟨E,pool,good⟩ := gh_tree_pool_of_active_images Z dc real ad th pt pair space cover
  exact gh_weak_to_strong Z dc real ad th sub ⟨P,pt,Q,H,T,E,pair,space,tree,pool,
    fun x xf => ⟨pass x xf,fun xa => good x xf ((pass x xf).mpr xa)⟩⟩

#print axioms gh_tree_pool_of_active_images
#print axioms gh_tree_presented_of_active_images
end UltimateL.Intro.RankMarker
