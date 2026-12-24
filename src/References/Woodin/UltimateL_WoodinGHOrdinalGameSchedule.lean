import UltimateL_WoodinGHOrdinalGameBallot
import UltimateL_WoodinGHRootDiffuse
import YesMetaZFC.SetTheory.Card.FiniteOrdinal

/-! The longest output cylinder forced by a history, truncated at the
history length. All maxima and all lengths are internal to the model.
There is no uniform continuity assumption and no fixed modulus. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhGameKnown / ghGameKnown_m (F s t) in M :=
  ⟪∀ x y, rd_entry0_sat_l(x,y,F) → s ⊆ x → t ⊆ y⟫

set_predicate GhLongestRead / ghLongestRead_m (w α F s t) in M using Z.1 :=
  ⟪∃ n ∈ w, ∃ k ∈ w, Fn0_d(n,α,s) ∧ Fn0_d(k,w,t) ∧ k ⊆ n ∧ GhGameKnown(F,s,t) ∧
    ∀ l ∈ w, l ⊆ n → ∀ u, Fn0_d(l,w,u) → GhGameKnown(F,s,u) → l ⊆ k⟫

variable {w α H I P R F C : M.Domain}

include Z in
theorem gh_ordinal_game_length {s a n m : M.Domain}
    (fn : Fn0_d n a s) (fm : Fn0_d m a s) : n = m :=
  Structure.IsDomainOf.eq Z.1 (fn0_function_l K fn).2.1 (fn0_function_l K fm).2.1

include Z in
theorem gh_game_same_prefix {a w x n s t : M.Domain}
    (xf : Fn0_d w a x) (sf : Fn0_d n a s) (tf : Fn0_d n a t)
    (sx : M.MemberSubset s x) (tx : M.MemberSubset t x) : s = t :=
  ((ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K xf).1).mpr sx).eq Z.1
    ((ds_restrict_iff_l J (fn0_function_l K tf) (fn0_function_l K xf).1).mpr tx)

include Z in
theorem gh_game_prefix_sub {a w x n k s t : M.Domain}
    (xf : Fn0_d w a x) (sf : Fn0_d n a s) (tf : Fn0_d k a t)
    (sx : M.MemberSubset s x) (tx : M.MemberSubset t x)
    (nk : M.MemberSubset n k) : M.MemberSubset s t :=
  ds_prefix_mono_l J (fn0_function_l K sf) (fn0_function_l K tf).1
    ((ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K xf).1).mpr sx)
    ((ds_restrict_iff_l J (fn0_function_l K tf) (fn0_function_l K xf).1).mpr tx) nk

set_option maxHeartbeats 1000000 in
theorem gh_ordinal_schedule (real : Baire_d J w R) (ne : ∃ a, M.mem a α)
    (hist : Fseq_space_d J w α H) (index : Fseq_space_d J w w I)
    (plays : M.IsFunctionSpace J P w α) (ff : Fn0_d P R F) :
    ∃ C, Fn0_d H I C ∧ ∀ s t, Rd_entry_d s t C → GhLongestRead (M := M) w α F s t := by
  have hw := real.1
  have ow := hw.isOrdinal K
  obtain ⟨a,aa⟩ := ne
  obtainₛ (point) C,cf,read := ⟪s ∈ H ↦ t ∈ I | GhLongestRead(w,α,F,s,t)⟫ using J
  case value =>
    intro s sh
    obtain ⟨n,nw,fs⟩ := (hist s).mp sh
    have sf := fn0_of_function_l K fs
    obtain ⟨l,ln,lw⟩ := hw.1.2 n nw
    obtainₛ D,law := ⟪k ∈ w | k ⊆ n ∧ ∃ t, Fn0_d(k,w,t) ∧ GhGameKnown(F,s,t)⟫
    have fin : Finite_d J w D := by
      refine ⟨l,lw,ZF.exists_inclusionInjection Z J ?_⟩
      intro k kd
      obtain ⟨kw,kn,_⟩ := (law k).mp kd
      rcases ow.compare_eq_l Z.1 kw nw with rfl|lt|gt
      · exact ln.predecessor_mem
      · exact (ln k).mpr (Or.inl lt)
      · exact (KP.mem_irrefl_d K n (kn n gt)).elim
    obtain ⟨o,zero,ow'⟩ := hw.1.1
    have od : M.mem o D := (law o).mpr ⟨ow',fun j jo => (zero j jo).elim,
      o,gh_empty_word zero w,fun _ _ _ _ j jo => (zero j jo).elim⟩
    obtain ⟨k,kd,maxi⟩ := ZF.finite_max_l J Z hw ow fin (fun i id => ((law i).mp id).1) ⟨o,od⟩
    obtain ⟨kw,kn,t,tf,known⟩ := (law k).mp kd
    have best m (mw : M.mem m w) (mn : M.MemberSubset m n) u (uf : Fn0_d m w u)
        (read : GhGameKnown (M := M) F s u) : M.MemberSubset m k := by
      rcases maxi m ((law m).mpr ⟨mw,mn,u,uf,read⟩) with mk|rfl
      · exact (ow.mem kw).transitive.memberSubset mk
      · exact fun _ h => h
    refine ⟨t,(index t).mpr ⟨k,kw,fn0_function_l K tf⟩,⟨n,nw,k,kw,sf,tf,kn,known,best⟩,?_⟩
    rintro u ⟨m,_,j,jw,fs',uf,jm,seen,top⟩
    obtain rfl := gh_ordinal_game_length Z sf fs'
    have jk := best j jw jm u uf seen
    have kj := top k kw kn t tf known
    obtain rfl := Z.1.eq_of_same_members k j fun i => ⟨kj i,jk i⟩
    obtain ⟨x,xf,sc,_⟩ := ds_extend_l J Z hw nw fs aa
    have sx := (ds_restrict_iff_l J fs xf.1).mp sc
    obtain ⟨y,yr,xy⟩ := ff.2.1 x ((plays x).mpr xf)
    exact gh_game_same_prefix Z (fn0_of_function_l K ((real.2 y).mp yr)) tf uf
      (known x y xy sx) (seen x y xy sx)
  exact ⟨C,fn0_of_function_l K cf,fun s t st => ((read s t).mp st).2⟩

include Z in
theorem gh_ordinal_schedule_mono {s t s' t' k l : M.Domain}
    (old : GhLongestRead (M := M) w α F s t)
    (new : GhLongestRead (M := M) w α F s' t')
    (ss' : M.MemberSubset s s') (tk : Fn0_d k w t) (tl : Fn0_d l w t') :
    M.MemberSubset k l := by
  obtain ⟨n,_,i,iw,sf,tf,in',seen,_⟩ := old
  obtain ⟨m,_,j,_,sf',tf',_,_,best⟩ := new
  obtain rfl := gh_ordinal_game_length Z tk tf
  obtain rfl := gh_ordinal_game_length Z tl tf'
  have nm : M.MemberSubset n m := by
    intro b bn
    obtain ⟨a,_,z,p,zs⟩ := sf.2.1 b bn
    exact (sf'.bound_l (show Rd_entry_d b a s' from ⟨z,p,ss' z zs⟩)).1
  exact best k iw (fun b bk => nm b (in' b bk)) t tk
    (fun x y xy sx => seen x y xy (fun z zs => sx z (ss' z zs)))


theorem gh_ordinal_schedule_cofinal {x y : M.Domain}
    (real : Baire_d J w R) (hist : Fseq_space_d J w α H)
    (plays : M.IsFunctionSpace J P w α) (ff : Fn0_d P R F)
    (schedule : Fn0_d H I C)
    (read : ∀ s t, Rd_entry_d s t C → GhLongestRead (M := M) w α F s t)
    (xy : Rd_entry_d x y F)
    (continuous : ∀ i, M.mem i w → ∃ n, M.mem n w ∧ ∀ z, M.mem z P →
      (∀ j, M.mem j n → ∀ b, M.mem b α → (Rd_entry_d j b x ↔ Rd_entry_d j b z)) →
      ∀ v, M.mem v R → Rd_entry_d z v F →
      ∀ j, M.mem j i → ∀ b, M.mem b w → (Rd_entry_d j b y ↔ Rd_entry_d j b v)) :
    ∀ i, M.mem i w → ∃ s t k, M.MemberSubset s x ∧ Rd_entry_d s t C ∧
      Fn0_d k w t ∧ M.MemberSubset i k := by
  have hw := real.1
  have ow := hw.isOrdinal K
  have xf := (plays x).mp (ff.bound_l xy).1
  have yf := (real.2 y).mp (ff.bound_l xy).2
  intro i iw
  obtain ⟨n,nw,forces⟩ := continuous i iw
  have bound : ∃ m, M.mem m w ∧ M.MemberSubset i m ∧ M.MemberSubset n m := by
    rcases ow.compare_eq_l Z.1 iw nw with rfl|lt|gt
    · exact ⟨i,iw,fun _ h => h,fun _ h => h⟩
    · exact ⟨n,nw,(ow.mem nw).transitive.memberSubset lt,fun _ h => h⟩
    · exact ⟨i,iw,fun _ h => h,(ow.mem iw).transitive.memberSubset gt⟩
  obtain ⟨m,mw,im,nm⟩ := bound
  obtain ⟨s,sf,sc,_⟩ := ds_prefix_l J Z hw xf mw
  obtain ⟨u,uf,uc,_⟩ := ds_prefix_l J Z hw yf iw
  have sx := (ds_restrict_iff_l J sf xf.1).mp sc
  obtain ⟨t,_,st⟩ := schedule.2.1 s ((hist s).mpr ⟨m,mw,sf⟩)
  obtain ⟨m',_,k,_,sf',tf,_,_,best⟩ := read s t st
  obtain rfl := gh_ordinal_game_length Z (fn0_of_function_l K sf) sf'
  refine ⟨s,t,k,sx,st,tf,best i iw im u (fn0_of_function_l K uf) ?_⟩
  intro z v zv sz
  have zp := (ff.bound_l zv).1
  have zf := (plays z).mp zp
  have cz := (ds_restrict_iff_l J sf zf.1).mpr sz
  have same j (jn : M.mem j n) b (_ : M.mem b α) : Rd_entry_d j b x ↔ Rd_entry_d j b z :=
    ⟨fun h => ((cz.2 j b).mp ((sc.2 j b).mpr ⟨nm j jn,h⟩)).2,
     fun h => ((sc.2 j b).mp ((cz.2 j b).mpr ⟨nm j jn,h⟩)).2⟩
  have eq := forces z zp same v (ff.bound_l zv).2 zv
  intro p pu
  obtain ⟨j,b,pair⟩ := uf.1.1 p pu
  have jb : Rd_entry_d j b u := ⟨p,pair,pu⟩
  obtain ⟨ji,jy⟩ := (uc.2 j b).mp jb
  obtain ⟨q,pr,qv⟩ := (eq j ji b (yf.output_mem_of_pairMember jy)).mp jy
  exact J.unique pr pair ▸ qv

#print axioms gh_ordinal_schedule
#print axioms gh_ordinal_schedule_mono
#print axioms gh_ordinal_schedule_cofinal
end UltimateL.Intro.RankMarker
