import UltimateL_WoodinGHMartinScoreApproximants
import UltimateL_WoodinGHMartinActualChildNorm
import UltimateL_WoodinGHResponseEquations

/-! The actual simultaneous comparison play under stabilized common
payoff scores. At every successor pair the two games use the very same
source norm and stem; the actual next digit is inserted before routing
the winning nonexpansive response. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal LargeCardinal
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Category
open UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate MSAligned / msAligned_m (w R e n x V σ P) in M using Z :=
  ⟪∀ a b, rd_entry0_sat_l(a,b,P) ↔ a ∈ R ∧ GhMSValue(w,R,n,x,e,σ,V,a,b)⟫

private set_predicate MSScoreReply / msScoreReply_m (w R e z x C N n D) in M using Z, J :=
  ⟪GhOneDelay(w,R,D) ∧ ∃ m σ τ V d P Q f,
    Formula.satisfies_isSuccessor_iff(m,n) ∧ rd_entry0_sat_l(n,σ,C) ∧
    rd_entry0_sat_l(m,τ,C) ∧ rd_entry0_sat_l(n,V,N) ∧ rd_entry0_sat_l(n,d,x) ∧
    MSAligned(w,R,e,n,x,V,τ,P) ∧ MSAligned(w,R,e,n,x,V,σ,Q) ∧
    GhMSWeak(f,P,Q) ∧ ∀ t y, rd_entry0_sat_l(t,y,D) →
      ∃ r ∈ R, cons_sat_l(z,d,t,r) ∧ rd_entry0_sat_l(r,y,f)⟫

theorem gh_ms_common_score_align {w R I e N X F σ i a n u x V : M.Domain}
    (real : Baire_d J w R) (enum : M.IsSetBijectionFromTo J e I w)
    (nv : ∀ d U U', Rd_entry_d d U N → Rd_entry_d d U' N → U = U')
    (col : GhMSCommonCoordinate Z w R I e N X F σ i a)
    (ui : Rd_entry_d u i e) (uf : Fn0_d n w u)
    (cut : M.IsRestrictionOf J u x n) (nV : Rd_entry_d n V N) :
    ∃ P, Rd_entry_d P a F ∧ MSAligned Z w R e n x V σ P := by
  obtain ⟨u',_,d,_,s,sr,U,P,_,u'i,u'f,u's,dU,read,pa⟩ := col
  have eq : u' = u := enum.1.2 _ _ _ u'i ui
  subst u'
  have ed : d = n := u'f.domain_eq_l Z.1 uf
  subst d
  have eu : U = V := nv _ _ _ dU nV
  subst U
  have scut := (ds_restrict_iff_l J (fn0_function_l K uf) ((real.2 s).mp sr).1).mpr u's
  have same : GhAgree (M:=M) n s x := fun k kn v =>
    ((scut.2 k v).trans (and_iff_right kn)).symm.trans ((cut.2 k v).trans (and_iff_right kn))
  refine ⟨P,pa,fun t b => (read t b).trans ?_⟩
  apply and_congr_right
  intro _
  refine ⟨?_,?_⟩
  · rintro ⟨p,pr,y,yr,ps,eval,yb⟩
    exact ⟨p,pr,y,yr,(gh_ms_paste_same_stem Z same).mp ps,eval,yb⟩
  · rintro ⟨p,pr,y,yr,px,eval,yb⟩
    exact ⟨p,pr,y,yr,(gh_ms_paste_same_stem Z same).mpr px,eval,yb⟩

set_option maxHeartbeats 1900000 in
theorem gh_ms_common_score_thread {w R I e N X F B η Y s h A x : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (idx : Fseq_space_d J w w I)
    (enum : M.IsSetBijectionFromTo J e I w) (sub : M.MemberSubset B R)
    (norms : ∀ n, M.mem n w → ∃ V, Rd_entry_d n V N)
    (unique : ∀ n V V', Rd_entry_d n V N → Rd_entry_d n V' N → V = V')
    (scores : ∀ σ g i a, Rd_entry_d σ g Y →
      (Rd_entry_d i a g ↔ M.mem i w ∧ GhMSCommonCoordinate Z w R I e N X F σ i a))
    (rank : ∀ P Q a b, Rd_entry_d P a F → Rd_entry_d Q b F → (GhMSCompare Z w R P Q ↔ a = b ∨ M.mem a b))
    (sf : Fn0_d w w s) (hf : Fn0_d w η h) (af : Fn0_d w B A) (xf : Fn0_d w w x)
    (diagonal : ∀ k, M.mem k w → ∀ σ, Rd_entry_d k σ A →
      ∃ g, Rd_entry_d σ g Y ∧ ∀ i, M.mem i k → ∀ p q,
        Rd_entry_d i p s → Rd_entry_d i q h → Rd_entry_d i p σ ∧ Rd_entry_d i q g) :
    ∃ C L z, Fn0_d w B C ∧ M.IsSetFunctionFromTo J L w R ∧ (∀ a, ¬ M.mem a z) ∧
     (∀ n σ p, Rd_entry_d n σ C → M.MemberSubset p n → GhAgree (M:=M) p s σ) ∧
     ∀ n m σ τ V t y, M.SuccessorOf m n → Rd_entry_d n σ C → Rd_entry_d m τ C →
       Rd_entry_d n V N → Rd_entry_d m t L → Rd_entry_d n y L →
       ∃ d r, Rd_entry_d n d x ∧ M.mem r R ∧ Cons_d J z d t r ∧
         ∀ a b, GhMSValue Z w R n x e τ V r b → GhMSValue Z w R n x e σ V y a →
           b = a ∨ M.mem b a := by
  let hw := real.1
  let ow := hw.isOrdinal K
  obtain ⟨U,C,uf,cf,words,cutoffs⟩ := gh_ms_score_approximants Z hw idx enum.1.1 xf af
  obtain ⟨z,zero,_⟩ := hw.1.1
  obtain ⟨Pool,space⟩ := ZF.exists_functionSpace Z J R R
  have coord {k σ i a : M.Domain} (kw : M.mem k w) (ks : Rd_entry_d k σ A)
      (ik : M.mem i k) (ia : Rd_entry_d i a h) : GhMSCommonCoordinate Z w R I e N X F σ i a := by
    obtain ⟨g,sg,look⟩ := diagonal k kw σ ks
    obtain ⟨p,_,ip⟩ := sf.2.1 i (ow.transitive k kw i ik)
    exact ((scores σ g i a sg).mp (look i ik p a ip ia).2).2
  obtainₛ W,ws := ⟪w ∪ Pool⟫
  obtainₛ T,_trel,tr := ⟪n,D ∈ W | MSScoreReply(w,R,e,z,x,C,N,n,D)⟫ using J
  have full : ∀ n, M.mem n w → ∃ D, M.mem D Pool ∧ Rd_entry_d n D T := by
    intro n nw
    obtain ⟨m,nm,mw⟩ := hw.1.2 n nw
    obtain ⟨σ,_,ns⟩ := cf.2.1 n nw
    obtain ⟨τ,_,mt⟩ := cf.2.1 m mw
    obtain ⟨k,kw,_,ks,kl⟩ := cutoffs n σ ns
    obtain ⟨l,lw,_,lt,ll⟩ := cutoffs m τ mt
    obtain ⟨i,iw,ni⟩ := uf.2.2 n nw
    obtain ⟨u,_,fu,rc,ui⟩ := words n i ni
    obtain ⟨a,_,ia⟩ := hf.2.1 i iw
    obtain ⟨V,nV⟩ := norms n nw
    obtain ⟨d,dw,nd⟩ := xf.2.1 n nw
    obtain ⟨P,pa,pread⟩ := gh_ms_common_score_align Z real enum unique
      (coord lw lt (ll n i (.inl nm.predecessor_mem) ni) ia) ui fu rc nV
    obtain ⟨Q,qa,qread⟩ := gh_ms_common_score_align Z real enum unique
      (coord kw ks (kl n i (.inr rfl) ni) ia) ui fu rc nV
    obtain ⟨f,lip,weak⟩ := (rank P Q a a pa qa).mpr (.inl rfl)
    obtain ⟨D,df,read,delay⟩ := gh_ms_prepend_response Z real zero dw lip
    have dp := (space D).mpr df
    refine ⟨D,dp,(tr n D).mpr ⟨(ws n).mpr (.inl nw),(ws D).mpr (.inr dp),⟨df,?_⟩,m,σ,τ,V,d,P,Q,f,nm,ns,mt,nV,nd,pread,qread,weak,?_⟩⟩
    · intro p pw q qw pq t _ t' _ y _ y' _ ty ty' near
      exact delay p q t t' y y' pw pq ty ty' near
    · intro t y ty
      exact ((read t y).mp ty).2
  obtain ⟨E,ef,select⟩ := dc_uniformize_l Z hw dc full
  have choice {n D : M.Domain} (nD : Rd_entry_d n D E) : MSScoreReply Z w R e z x C N n D :=
    ((tr n D).mp (select n D nD)).2.2
  obtain ⟨L,lf,solve⟩ := gh_solve_response_equations Z real (fn0_function_l K ef)
    (fun _ _ nD => (choice nD).1.1) (by
      intro i D p q t t' y y' iD pw pq ty ty' near
      have d := (choice iD).1
      obtain ⟨q',pq',q'w⟩ := hw.1.2 p pw
      have qw := (pq'.eq Z.1 pq) ▸ q'w
      exact d.2 p pw q qw pq t (d.1.input_mem_of_pairMember ty) t' (d.1.input_mem_of_pairMember ty')
        y (d.1.output_mem_of_pairMember ty) y' (d.1.output_mem_of_pairMember ty') ty ty' near)
  refine ⟨C,L,z,cf,lf,zero,?_,?_⟩
  · intro n σ p nσ pn i ip a
    obtain ⟨k,kw,nk,ks,_⟩ := cutoffs n σ nσ
    obtain ⟨g,sg,look⟩ := diagonal k kw σ ks
    have ik := nk i (pn i ip)
    obtain ⟨b,_,ib⟩ := hf.2.1 i (ow.transitive k kw i ik)
    constructor
    · exact fun ia => (look i ik a b ia ib).1
    · intro ia
      obtain ⟨d,_,id'⟩ := sf.2.1 i (ow.transitive k kw i ik)
      have eq : d = a := ((real.2 σ).mp (sub σ (cf.bound_l nσ).2)).1.2 _ _ _ (look i ik d b id' ib).1 ia
      exact eq ▸ id'
  · intro n m σ τ V t y sm ns mt nV ml nl
    have nw := (cf.bound_l ns).1
    obtain ⟨D,_,nD⟩ := ef.2.1 n nw
    obtain ⟨delay,m',σ',τ',V',d,P,Q,f,sm',ns',mt',nV',nd,pa,qa,weak,read⟩ := choice nD
    have em : m' = m := sm'.eq Z.1 sm
    subst m'
    have es : σ' = σ := (fn0_function_l K cf).1.2 _ _ _ ns' ns
    subst σ'
    have et : τ' = τ := (fn0_function_l K cf).1.2 _ _ _ mt' mt
    subst τ'
    have ev : V' = V := unique _ _ _ nV' nV
    subst V'
    obtain ⟨y',_,ty⟩ := delay.1.2.2 t (lf.output_mem_of_pairMember ml)
    have eq : y' = y := lf.1.2 _ _ _ (solve n m D t y' sm nD ml ty) nl
    subst y'
    obtain ⟨r,rr,cons,fy⟩ := read t y ty
    refine ⟨d,r,nd,rr,cons,fun a b u v => ?_⟩
    exact weak r y b a fy ((pa r b).mpr ⟨rr,u⟩)
      ((qa y a).mpr ⟨lf.output_mem_of_pairMember nl,v⟩)

#print axioms gh_ms_common_score_align
#print axioms gh_ms_common_score_thread
end UltimateL.Intro.RankMarker
