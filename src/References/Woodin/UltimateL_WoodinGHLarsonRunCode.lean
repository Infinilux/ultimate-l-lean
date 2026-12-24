import UltimateL_WoodinGHLarsonConcreteCheck
import UltimateL_WoodinGHOrdinalGamePullback
import YesMetaZFC.SetTheory.Descriptive.Coding.RealChoice
import YesMetaZFC.SetTheory.Ord.SubsetRank

/-! The continuous real code for Larson's countable restriction uses
occurrences of moves, so repetition is recorded by an equality bit.
It never sorts the range of a complete play. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- The legal alphabet is the actual union of the two domains, not
the entire bound κ. Enumerate this alphabet by its own order type.
This lemma supplies the bijection; it does not transfer strategies. -/
theorem gh_larson_legal_alphabet_ordinal {κ θ P B : M.Domain}
    (oθ : M.IsOrdinal θ) (lt : M.mem κ θ)
    (small : ∀ a, GhLarsonLegalLabel P B a → M.mem a κ)
    (nonempty : ∃ a, GhLarsonLegalLabel P B a) :
    ∃ D α f, (∀ a, M.mem a D ↔ GhLarsonLegalLabel P B a) ∧
      M.IsOrdinal α ∧ M.mem α θ ∧ (∃ a, M.mem a α) ∧ M.IsSetBijectionFromTo J f α D := by
  obtainₛ D,dD := ⟪a ∈ κ | GhLarsonLegalLabel(P,B,a)⟫
  have sub : M.MemberSubset D κ := fun a da => ((dD a).mp da).1
  have ord := oθ.mem lt
  obtain ⟨α,r,rank⟩ := or_subset_rank_l J Z ord sub
  have aκ := (or_subset_rank_below_l J Z ord sub rank).2
  have aθ : M.mem α θ := by
    rcases KP.ordinal_trichotomy_l K rank.1 ord with eq|low|high
    · exact eq.symm ▸ lt
    · exact oθ.transitive _ lt _ low
    · exact (KP.mem_irrefl_d K κ (aκ κ high)).elim
  obtain ⟨f,bj⟩ := ZF.exists_inverseBijection Z J rank.2.1
  obtain ⟨a,ok⟩ := nonempty
  obtain ⟨i,ia,_⟩ := bj.2 a ((dD a).mpr ⟨small a ok,ok⟩)
  exact ⟨D,α,f,fun b => (dD b).trans ⟨And.right,fun h => ⟨small b h,h⟩⟩,rank.1,aθ,⟨i,ia⟩,bj⟩

set_predicate GhLarsonCodeSlot / ghLarsonCodeSlot_m (N k t i j d) in M using J :=
  ⟪∃ u v, Np_d(N,t,u,k) ∧ Np_d(N,i,v,u) ∧ Np_d(N,j,d,v)⟫

private theorem larson_slot_total {w N k : M.Domain} (np : Npair_d J w N) (kw : M.mem k w) :
    ∃ t i j d, M.mem i w ∧ M.mem j w ∧ GhLarsonCodeSlot Z N k t i j d := by
  obtain ⟨t,u,_,uw,tu⟩ := np_surj_l J np kw
  obtain ⟨i,v,iw,vw,iv⟩ := np_surj_l J np uw
  obtain ⟨j,d,jw,_,jd⟩ := np_surj_l J np vw
  exact ⟨t,i,j,d,iw,jw,u,v,tu,iv,jd⟩

private theorem larson_slot_unique {w N k t i j d t' i' j' d' : M.Domain} (np : Npair_d J w N)
    (h : GhLarsonCodeSlot Z N k t i j d) (h' : GhLarsonCodeSlot Z N k t' i' j' d') :
    t=t' ∧ i=i' ∧ j=j' ∧ d=d' := by
  obtain ⟨u,v,tu,iv,jd⟩ := h
  obtain ⟨u',v',tu',iv',jd'⟩ := h'
  obtain ⟨tt,eq⟩ := np_injective_l J np tu tu'
  subst u'
  obtain ⟨ii,eq⟩ := np_injective_l J np iv iv'
  subst v'
  obtain ⟨jj,dd⟩ := np_injective_l J np jd jd'
  exact ⟨tt,ii,jj,dd⟩

private theorem larson_slot_bound {w N n : M.Domain} (hw : M.IsOmega w) (np : Npair_d J w N)
    (nw : M.mem n w) :
    ∃ m, M.mem m w ∧ ∀ k t i j d, M.mem k n → GhLarsonCodeSlot Z N k t i j d →
      M.mem i m ∧ M.mem j m := by
  obtainₛ (point) U,uf,uU := ⟪k ∈ w ↦ i ∈ w | ∃ t j d, GhLarsonCodeSlot(N,k,t,i,j,d)⟫ using J
  case value =>
    intro k kw
    obtain ⟨t,i,j,d,iw,_,s⟩ := larson_slot_total Z np kw
    refine ⟨i,iw,⟨t,j,d,s⟩,?_⟩
    rintro i' ⟨t',j',d',s'⟩
    exact (larson_slot_unique Z np s s').2.1
  obtainₛ (point) V,vf,vV := ⟪k ∈ w ↦ j ∈ w | ∃ t i d, GhLarsonCodeSlot(N,k,t,i,j,d)⟫ using J
  case value =>
    intro k kw
    obtain ⟨t,i,j,d,_,jw,s⟩ := larson_slot_total Z np kw
    refine ⟨j,jw,⟨t,i,d,s⟩,?_⟩
    rintro j' ⟨t',i',d',s'⟩
    exact (larson_slot_unique Z np s s').2.2.1
  obtain ⟨a,aw,ab⟩ := omega_fn_bound_l J Z hw uf n nw
  obtain ⟨b,bw,bb⟩ := omega_fn_bound_l J Z hw vf n nw
  have ow := hw.isOrdinal K
  have upper : ∃ m, M.mem m w ∧ M.MemberSubset a m ∧ M.MemberSubset b m := by
    rcases ow.compare_eq_l Z.1 aw bw with rfl|lt|gt
    · exact ⟨a,aw,fun _ h => h,fun _ h => h⟩
    · exact ⟨b,bw,(ow.mem bw).transitive.memberSubset lt,fun _ h => h⟩
    · exact ⟨a,aw,fun _ h => h,(ow.mem aw).transitive.memberSubset gt⟩
  obtain ⟨m,mw,am,bm⟩ := upper
  refine ⟨m,mw,?_⟩
  intro k t i j d kn s
  have kw := ow.transitive n nw k kn
  exact ⟨am i (ab k i kn ((uU k i).mpr ⟨kw,t,j,d,s⟩)),
    bm j (bb k j kn ((vV k j).mpr ⟨kw,t,i,d,s⟩))⟩

/-- Six tags designate equality of occurrences, condition membership,
dense-index membership, order, a dense-row entry and a name entry. -/
set_predicate GhLarsonCodeRelation / ghLarsonCodeRelation_m (P L B τ t₀ t₁ t₂ t₃ t₄ t₅ t a b j d) in M :=
  ⟪(GhEqual(t,t₀) ∧ GhEqual(a,b)) ∨
    (GhEqual(t,t₁) ∧ a ∈ P) ∨
    (GhEqual(t,t₂) ∧ ∃ D, rd_entry0_sat_l(a,D,B)) ∨
    (GhEqual(t,t₃) ∧ rd_entry0_sat_l(a,b,L)) ∨
    (GhEqual(t,t₄) ∧ ∃ D, rd_entry0_sat_l(a,D,B) ∧ b ∈ D) ∨
    (GhEqual(t,t₅) ∧ GhLarsonNamePair(τ,a,j,d))⟫

set_predicate GhLarsonSubcodeBit / ghLarsonSubcodeBit_m (N P L B τ t₀ t₁ t₂ t₃ t₄ t₅ y k) in M using Z :=
  ⟪∃ t i j d a b, GhLarsonCodeSlot(N,k,t,i,j,d) ∧ rd_entry0_sat_l(i,a,y) ∧ rd_entry0_sat_l(j,b,y) ∧
    GhLarsonCodeRelation(P,L,B,τ,t₀,t₁,t₂,t₃,t₄,t₅,t,a,b,j,d)⟫

set_predicate GhLarsonEncodedRun / ghLarsonEncodedRun_m (w N P L B τ t₀ t₁ t₂ t₃ t₄ t₅ o e y c) in M using Z :=
  ⟪Fn0_d(w,w,c) ∧ ∀ k a, rd_entry0_sat_l(k,a,c) ↔ k ∈ w ∧
    ((GhLarsonSubcodeBit(N,P,L,B,τ,t₀,t₁,t₂,t₃,t₄,t₅,y,k) ∧ GhEqual(a,e)) ∨
    (¬ GhLarsonSubcodeBit(N,P,L,B,τ,t₀,t₁,t₂,t₃,t₄,t₅,y,k) ∧ GhEqual(a,o)))⟫

private theorem larson_encode_run {w N P L B τ t₀ t₁ t₂ t₃ t₄ t₅ o e y : M.Domain}
    (ow : M.mem o w) (ew : M.mem e w) :
    ∃ c, GhLarsonEncodedRun Z w N P L B τ t₀ t₁ t₂ t₃ t₄ t₅ o e y c := by
  classical
  obtainₛ (point) c,cf,read := ⟪k ∈ w ↦ a ∈ w |
    (GhLarsonSubcodeBit(N,P,L,B,τ,t₀,t₁,t₂,t₃,t₄,t₅,y,k) ∧ GhEqual(a,e)) ∨
    (¬ GhLarsonSubcodeBit(N,P,L,B,τ,t₀,t₁,t₂,t₃,t₄,t₅,y,k) ∧ GhEqual(a,o))⟫ using J
  case value =>
    intro k _
    by_cases h : GhLarsonSubcodeBit Z N P L B τ t₀ t₁ t₂ t₃ t₄ t₅ y k
    · exact ⟨e,ew,.inl ⟨h,rfl⟩,fun _ q =>
        q.elim (fun v => v.2.symm) (fun v => (v.1 h).elim)⟩
    · exact ⟨o,ow,.inr ⟨h,rfl⟩,fun _ q =>
        q.elim (fun v => (h v.1).elim) (fun v => v.2.symm)⟩
  exact ⟨c,fn0_of_function_l K cf,read⟩

private theorem larson_encoded_unique {w N P L B τ t₀ t₁ t₂ t₃ t₄ t₅ o e y c c' : M.Domain}
    (a : GhLarsonEncodedRun Z w N P L B τ t₀ t₁ t₂ t₃ t₄ t₅ o e y c)
    (b : GhLarsonEncodedRun Z w N P L B τ t₀ t₁ t₂ t₃ t₄ t₅ o e y c') : c=c' :=
  (fn0_function_l K a.1).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K b.1).1.1
    (fun k d => (a.2 k d).trans (b.2 k d).symm)

set_option maxHeartbeats 2200000 in
theorem gh_larson_run_code_continuous
    {w R κ Runs N P L B τ t₀ t₁ t₂ t₃ t₄ t₅ o e : M.Domain}
    (real : Baire_d J w R) (np : Npair_d J w N) (runs : M.IsFunctionSpace J Runs w κ)
    (ow : M.mem o w) (ew : M.mem e w) :
    ∃ F, GhOrdinalContinuous w κ Runs R F ∧ ∀ y c,
      Rd_entry_d y c F ↔ M.mem y Runs ∧ GhLarsonEncodedRun Z w N P L B τ t₀ t₁ t₂ t₃ t₄ t₅ o e y c := by
  obtainₛ (point) F,ff,read := ⟪y ∈ Runs ↦ c ∈ R |
    GhLarsonEncodedRun(w,N,P,L,B,τ,t₀,t₁,t₂,t₃,t₄,t₅,o,e,y,c)⟫ using J
  case value =>
    intro y _
    obtain ⟨c,cc⟩ := larson_encode_run Z (N:=N) (P:=P) (L:=L) (B:=B) (τ:=τ)
      (t₀:=t₀) (t₁:=t₁) (t₂:=t₂) (t₃:=t₃) (t₄:=t₄) (t₅:=t₅) (y:=y) ow ew
    exact ⟨c,(real.2 c).mpr (fn0_function_l K cc.1),cc,fun _ => larson_encoded_unique Z cc⟩
  refine ⟨F,⟨fn0_of_function_l K ff,?_⟩,read⟩
  intro x xp u _ xu n nw
  obtain ⟨m,mw,bound⟩ := larson_slot_bound Z real.1 np nw
  refine ⟨m,mw,?_⟩
  intro y yp near v _ yv k kn d _
  have xf := (runs x).mp xp
  have yf := (runs y).mp yp
  have agree : GhLarsonSubcodeBit Z N P L B τ t₀ t₁ t₂ t₃ t₄ t₅ x k ↔
      GhLarsonSubcodeBit Z N P L B τ t₀ t₁ t₂ t₃ t₄ t₅ y k := by
    constructor
    · rintro ⟨t,i,j,a,b,c,slot,xi,xj,h⟩
      obtain ⟨im,jm⟩ := bound k t i j a kn slot
      exact ⟨t,i,j,a,b,c,slot,(near i im b (xf.output_mem_of_pairMember xi)).mp xi,
        (near j jm c (xf.output_mem_of_pairMember xj)).mp xj,h⟩
    · rintro ⟨t,i,j,a,b,c,slot,yi,yj,h⟩
      obtain ⟨im,jm⟩ := bound k t i j a kn slot
      exact ⟨t,i,j,a,b,c,slot,(near i im b (yf.output_mem_of_pairMember yi)).mpr yi,
        (near j jm c (yf.output_mem_of_pairMember yj)).mpr yj,h⟩
  exact (((read _ _).mp xu).2.2 k d).trans
    ((and_congr Iff.rfl (or_congr (and_congr agree Iff.rfl) (and_congr (not_congr agree) Iff.rfl))).trans
      (((read _ _).mp yv).2.2 k d).symm)

/-- When the two bit digits are distinct, reading one slot gives back
exactly the underlying tagged relation. -/
theorem gh_larson_code_read_relation {w κ N P L B τ t₀ t₁ t₂ t₃ t₄ t₅ o e y c k t i j d a b : M.Domain}
    (np : Npair_d J w N) (ne : o ≠ e) (yf : M.IsSetFunctionFromTo J y w κ)
    (yc : GhLarsonEncodedRun Z w N P L B τ t₀ t₁ t₂ t₃ t₄ t₅ o e y c)
    (slot : GhLarsonCodeSlot Z N k t i j d) (ia : Rd_entry_d i a y) (jb : Rd_entry_d j b y) :
    Rd_entry_d k e c ↔ GhLarsonCodeRelation P L B τ t₀ t₁ t₂ t₃ t₄ t₅ t a b j d := by
  have kw : M.mem k w := by
    obtain ⟨_,_,p,_,_⟩ := slot
    exact (np_type_l J np p).2.2
  refine (yc.2 k e).trans ?_
  constructor
  · rintro ⟨_,h|⟨_,eq⟩⟩
    · obtain ⟨t',i',j',d',a',b',s',ia',jb',h'⟩ := h.1
      obtain ⟨rfl,rfl,rfl,rfl⟩ := larson_slot_unique Z np slot s'
      obtain rfl := yf.1.2 i a a' ia ia'
      obtain rfl := yf.1.2 j b b' jb jb'
      exact h'
    · exact (ne eq.symm).elim
  · exact fun h => ⟨kw,.inl ⟨⟨t,i,j,d,a,b,slot,ia,jb,h⟩,rfl⟩⟩

/-- If the actual exact winning set is contained in a continuously
presented sound payoff, a second-player win for the latter would also
win the exact game. Only this inclusion, not equality, is needed. The
two payoffs must have the same alphabet and the same legal histories. -/
theorem gh_larson_iwin_of_sound_pullback
    {w R θ κ H O Runs C F W Exact : M.Domain}
    (det : GhOrdinalDeterminacy Z w R θ) (lt : M.mem κ θ)
    (nz : ∃ a, M.mem a κ) (hist : Fseq_space_d J w κ H)
    (runs : M.IsFunctionSpace J Runs w κ) (parity : Gs_parity_d (M:=M) w O)
    (cr : M.MemberSubset C R) (cont : GhOrdinalContinuous w κ Runs R F)
    (pre : GhOrdinalPreimage (M:=M) Runs C F W)
    (incl : M.MemberSubset Exact W)
    (noSecond : ¬∃ s, GhOrdinalWin (M:=M) false w κ H O Runs Exact s) :
    ∃ s, GhOrdinalWin (M:=M) true w κ H O Runs W s := by
  have rs y : M.mem y Runs ↔ Fn0_d w κ y :=
    (runs y).trans ⟨fn0_of_function_l K,fn0_function_l K⟩
  obtain ⟨A,pull,win⟩ := det κ lt nz H Runs O C F hist rs parity cr cont
  have eq : A = W := by
    apply Z.1.eq_of_same_members
    intro y
    constructor
    · intro ya
      have yr := pull.1 y ya
      exact (pre.2 y yr).mpr ((pull.2 y yr).mp ya)
    · intro yw
      have yr := pre.1 y yw
      exact (pull.2 y yr).mpr ((pre.2 y yr).mp yw)
  rw [eq] at win
  rcases win with iwin|⟨s,sf,swin⟩
  · exact iwin
  · exact (noSecond ⟨s,sf,fun y yr fol ye => swin y yr fol (incl y ye)⟩).elim

#print axioms gh_larson_legal_alphabet_ordinal
#print axioms gh_larson_run_code_continuous
#print axioms gh_larson_code_read_relation
#print axioms gh_larson_iwin_of_sound_pullback
end UltimateL.Intro.RankMarker
