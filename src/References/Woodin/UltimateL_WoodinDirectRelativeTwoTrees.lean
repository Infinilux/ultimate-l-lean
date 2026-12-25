import UltimateL_WoodinGHFamilyAlternatives
import UltimateL_WoodinGHOrdinalTreeTrace
import UltimateL_WoodinGHCodedTransfer
import UltimateL_SteelForcingLift
import UltimateL_WoodinGHReflectingRanks
import UltimateL_WoodinRelativeLabelPartition

/-! The two outer projections can be provided directly. They need not
be obtained from a common transitive carrier or a membership graph. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 900000
open LargeCardinal Pmax


open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded FilterZF Pmax LargeCardinal Internal
variable {w R A S θ α κ E P Q U F T B f g b x L V : M.Domain}

def GhDirectOrdinalProjection (w P E : M.Domain) : Prop :=
  ∃ Q H T, M.IsCartesianProduct J Q w P ∧ Fseq_space_d J w Q H ∧ Tree_d H T ∧
    ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q H T x ↔ M.mem x E)

set_option maxHeartbeats 1400000 in
theorem gh_direct_all_tree_codes_below_seed_norm {w R B S κ Q N T H : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (t : Seed (M:=M) B R S)
    (card : M.IsInfiniteCardinal J w κ) (named : La_d S H)
    (norm : M.IsSetFunctionFromTo J H R κ) (onto : M.IsSetSurjectiveOnto J H R κ)
    (prod : M.IsCartesianProduct J Q w κ) (fs : Fseq_space_d J w Q N)
    (sub : M.MemberSubset T N) : La_d S T := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z t.transitive
  let k := ZF.modelsKP W
  let I := kp_pair_l k
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let r := t.real Z
  obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W (la_inner_l Z t.transitive) (r:=r) real
  obtain rfl : w=e.map v := ((image_omega_kp_l e.map e.inj e.full W K hv.1).eq_l Z.1 real.1).symm
  let a : L.Domain := ⟨κ,la_ordinal_l S (ZF.models_kpi_l Z) t.transitive card.1.1⟩
  have ca : L.IsCardinal I a := KP.kp_cardinal_reflect_l k K e.map e.inj e.full card.1
  have vs : M.MemberSubset (e.map v) κ := by
    rcases KP.ordinal_trichotomy_l K (real.1.isOrdinal K) card.1.1 with eq|lt|gt
    · exact eq ▸ fun _ => id
    · exact card.1.1.transitive.memberSubset lt
    · exact False.elim ((ZF.omega_cardinal_l J Z real.1).2 κ gt
        (ZF.equinumerous_of_cardinalLessOrEqual Z J
          (ZF.exists_inclusionInjection Z J ((real.1.isOrdinal K).transitive.memberSubset gt)) card.2))
  have inf : L.IsInfiniteCardinal I v a :=
    ⟨ca,ZF.exists_inclusionInjection W I (fun i iv => vs i.val iv)⟩
  obtain ⟨q,hq⟩ := ZF.exists_cartesianProduct W I v a
  have hq' : M.IsCartesianProduct J (e.map q) (e.map v) κ := image_product_l e.map e.inj e.full hq
  obtain rfl : Q=e.map q := Z.1.eq_of_same_members _ _ fun i => (prod i).trans (hq' i).symm
  obtain ⟨f,hf⟩ := ZF.fseq_space_exists_l I W hv.1 q
  have hf' := image_fseq_l W Z e.map e.inj e.full hv.1 real.1 hf
  obtain rfl : N=e.map f := Z.1.eq_of_same_members _ _ fun i => (fs i).trans (hf' i).symm
  obtain ⟨id,ii,_⟩ := ZF.exists_identityBijection W I a
  obtain ⟨h,small⟩ := ZF.fseq_bound_l I W hv.1 inf (ZF.infinite_product_l I W hv.1 inf inf.2 ⟨id,ii⟩ hq) hf
  let n : L.Domain := ⟨H,named⟩
  obtain ⟨P,_,pow⟩ := gh_coded_powerset_ad Z k e (w:=v) (R:=r) (F:=n) (θ:=a)
    real ad card.1.1 norm.1.2 onto small
  obtain ⟨b,_,eq⟩ := (e.full P T).mp ((pow T).mpr sub)
  exact eq ▸ b.property

theorem gh_direct_projection_alphabet_injection (hw : M.IsOmega w)
    (small : M.CardinalLessOrEqual J P κ) (prj : GhDirectOrdinalProjection Z w P E) :
    GhDirectOrdinalProjection Z w κ E := by
  obtain ⟨e,inj⟩ := small
  obtain ⟨Q,H,T,pr,fs,tr,read⟩ := prj
  obtainₛ D,pair := ⟪w × κ⟫ using J
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l J Z hw D
  obtain ⟨_,map⟩ := exists_coord_inj Z pr pair inj
  obtain ⟨U,tr',_,same⟩ := recode_tree_of_inj Z hw map fs gs tr
  exact ⟨D,G,U,pair,gs,tr',fun x xf => (same x).trans (read x xf)⟩

variable {n s t H D Y : M.Domain}
theorem gh_direct_subword_range (sf : M.IsSetFunctionFromTo J s n A)
    (tf : M.IsSetFunctionFromTo J t m Q) (st : M.MemberSubset s t) :
    M.IsSetFunctionFromTo J s n Q := by
  refine ⟨sf.1,sf.2.1,?_⟩
  intro i h
  obtain ⟨v,_,p,iv,ps⟩ := sf.2.2 i h
  exact ⟨v,tf.output_mem_of_pairMember ⟨p,iv,st p ps⟩,p,iv,ps⟩


section Bounded
variable (real : Baire_d J w R)
    (pair : M.IsCartesianProduct J Q w κ)
    (space : Fseq_space_d J w Q H) (tree : Tree_d (M:=M) H T)

set_predicate GhDirectBoundedProjection / ghDirectBoundedProjection_m (w H T P x) in M using J :=
  ⟪∃ D, Formula.satisfies_isCartesianProduct_iff(D,w,P) ∧ tp_projection_sat_l(w,w,D,H,T,x)⟫

include Z in
theorem gh_direct_bounded_projection_iff (p : M.IsCartesianProduct J D w P) :
    GhDirectBoundedProjection Z w H T P x ↔ Tp_projection_d J w w D H T x := by
  refine ⟨?_,fun h => ⟨D,p,h⟩⟩
  rintro ⟨L,h,proj⟩
  obtain rfl := Z.1.eq_of_same_members L D fun y => (h y).trans (p y).symm
  exact proj

include pair in
theorem gh_direct_alphabet_product (sub : M.MemberSubset P κ) (p : M.IsCartesianProduct J D w P) :
    M.MemberSubset D Q := by
  intro y yd
  obtain ⟨a,aw,b,bp,ab⟩ := (p y).mp yd
  exact (pair y).mpr ⟨a,aw,b,sub b bp,ab⟩

include pair in
theorem gh_direct_bounded_projection_up (sub : M.MemberSubset P κ)
    (h : GhDirectBoundedProjection Z w H T P x) : Tp_projection_d J w w Q H T x := by
  obtain ⟨_,p,q,f,b,c⟩ := h
  exact ⟨q,f.mono_target_l J (gh_direct_alphabet_product Z pair sub p),b,c⟩

include real pair space tree in
set_option maxHeartbeats 1700000 in
theorem gh_direct_bounded_projection_tree (sub : M.MemberSubset P κ)
    (law : ∀ x, M.mem x Y ↔ M.mem x R ∧ GhDirectBoundedProjection Z w H T P x) :
    GhDirectOrdinalProjection Z w P Y := by
  obtain ⟨D,p⟩ := ZF.exists_cartesianProduct Z J w P
  have low := gh_direct_alphabet_product Z pair sub p
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l J Z real.1 D
  obtainₛ S,cut := ⟪s ∈ G | s ∈ T⟫
  have gh : M.MemberSubset G H := by
    intro s sg
    obtain ⟨n,nw,sf⟩ := (gs s).mp sg
    exact (space s).mpr ⟨n,nw,sf.mono_target_l J low⟩
  refine ⟨D,G,S,p,gs,⟨fun s h => ((cut s).mp h).1,?_⟩,?_⟩
  · intro s hs t tg ts
    exact (cut t).mpr ⟨tg,tree.2 s ((cut s).mp hs).2 t (gh t tg) ts⟩
  intro x xf
  have right := (law x).trans ((and_iff_right ((real.2 _).mpr (fn0_function_l K xf))).trans
    (gh_direct_bounded_projection_iff Z p))
  refine Iff.trans ?_ right.symm
  constructor
  · rintro ⟨q,qf,br,left⟩
    refine ⟨q,qf,?_,left⟩
    intro s sh sq
    obtain ⟨n,nw,sf⟩ := (space s).mp sh
    exact ((cut s).mp (br s ((gs s).mpr ⟨n,nw,gh_direct_subword_range Z sf qf sq⟩) sq)).2
  rintro ⟨q,qf,br,left⟩
  exact ⟨q,qf,fun s sg sq => (cut s).mpr ⟨sg,br s (gh s sg) sq⟩,left⟩


end Bounded

theorem gh_direct_relative_alphabet_bound (real : Baire_d J w R) (seed : Seed (M:=M) A R S)
    (rel : ThetaAt Z seed θ) (lt : M.mem α θ) :
    ∃ κ, M.mem κ θ ∧ M.IsInfiniteCardinal J w κ ∧ M.CardinalLessOrEqual J α κ := by
  have ord : M.IsOrdinal θ := by
    obtain ⟨d,rfl,h⟩ := rel
    let W := la_model_zf_l S Z seed.transitive
    let e : FullMap (relativeModel Z S) M := ⟨Subtype.val,
      (la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
    exact (image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp h.1
  have wt : M.mem w θ := by
    obtain ⟨d,rfl,h⟩ := rel
    let W := la_model_zf_l S Z seed.transitive
    let e : FullMap (relativeModel Z S) M := ⟨Subtype.val,
      (la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
    obtain ⟨p,pd,_⟩ := (e.full d α).mp lt
    obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W (la_inner_l Z seed.transitive)
      (r:=seed.real Z) real
    have eq := (image_omega_kp_l e.map e.inj e.full W K hv.1).eq_l Z.1 real.1
    obtain ⟨m,_,_,vm,md,_⟩ := gh_reflecting_ranks W hv h pd p
    exact eq ▸ (e.mem.mpr (h.1.transitive m md v vm))
  obtain ⟨κ,low,inf,inj,_⟩ := ZF.common_cardinal_l J Z ord wt lt wt
  exact ⟨κ,low,inf,inj⟩

variable {H : M.Domain}

theorem gh_direct_relative_tree_return
    (real : Baire_d J w R) (ad : AD_d J)
    (seed : Seed (M:=M) A R S) (rel : ThetaAt Z seed θ)
    {v : (relativeModel Z S).Domain} (hv : (relativeModel Z S).IsOmega v)
    (inf : M.IsInfiniteCardinal J w κ) (lt : M.mem κ θ)
    (er : M.MemberSubset E R) (p : GhDirectOrdinalProjection Z w κ E) :
    ∃ B m : (relativeModel Z S).Domain, B.val=E ∧ m.val=κ ∧
      (relativeModel Z S).IsOrdinal m ∧
      GhDirectOrdinalProjection (la_model_zf_l S Z seed.transitive) v m B := by
  let N := relativeModel Z S
  let W := la_model_zf_l S Z seed.transitive
  let k := ZF.modelsKP W
  let I := kp_pair_l k
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,
    (la_inner_l Z seed.transitive).full⟩
  obtain rfl : w = e.map v := ((image_omega_kp_l e.map e.inj e.full W K hv).eq_l Z.1 real.1).symm
  obtain ⟨d,rfl,h⟩ := rel
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨_,fn,_⟩ := inf.2
  obtain ⟨i,ik,_⟩ := fn.2.2 z zw
  let m : N.Domain := ⟨κ,la_ordinal_l S (ZF.models_kpi_l Z) seed.transitive inf.1.1⟩
  obtain ⟨i',im,_⟩ := (e.full m i).mp ik
  obtain ⟨G,norm,onto⟩ : ∃ G, N.IsSetFunctionFromTo I G (seed.real Z) m ∧
        N.IsSetSurjectiveOnto I G (seed.real Z) m := by
    apply Classical.byContradiction
    intro no
    exact h.2.2 m (e.mem.mp lt) ⟨⟨i',im⟩,no⟩
  have on : M.IsSetSurjectiveOnto J (e.map G) R κ := by
    intro y yk
    obtain ⟨a,am,rfl⟩ := (e.full m y).mp yk
    obtain ⟨z,zr,za⟩ := onto a am
    exact ⟨z.val,zr,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 z a G).mp za⟩
  have no := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full norm
  obtain ⟨Q,H,T,prod,fs,tree,law⟩ := p
  have ts := gh_direct_all_tree_codes_below_seed_norm Z real ad seed inf G.property no on prod fs tree.1
  have om : N.IsOrdinal m := (KP.kp_ord_image_l k K e.map e.inj e.full).mpr inf.1.1
  obtain ⟨q,hq⟩ := ZF.exists_cartesianProduct W I v m
  have hq' : M.IsCartesianProduct J (e.map q) (e.map v) κ := image_product_l e.map e.inj e.full hq
  obtain rfl : Q=e.map q := Z.1.eq_of_same_members _ _ fun i => (prod i).trans (hq' i).symm
  obtain ⟨u,hu⟩ := ZF.fseq_space_exists_l I W hv q
  have hu' := image_fseq_l W Z e.map e.inj e.full hv real.1 hu
  obtain rfl : H=e.map u := Z.1.eq_of_same_members _ _ fun i => (fs i).trans (hu' i).symm
  let t : N.Domain := ⟨T,ts⟩
  have tr : Tree_d (M:=N) u t := by
    refine ⟨fun s hs => e.mem.mp (tree.1 s.val hs),?_⟩
    intro s su b bu bs
    exact e.mem.mp (tree.2 s.val su b.val bu ((image_subset_iff_l e.map e.inj e.full).mpr bs))
  have abs {y : N.Domain} := gh_ordinal_tree_projection_absolute W Z e hv om hq hu hu' tr (x:=y)
  have hit {y : N.Domain} (yf : Fn0_d v v y) :=
    abs.trans (law y.val ((rq_fn_image_l W Z e.map e.inj e.full v v y).mp yf))
  obtain ⟨E',read⟩ := tp_payoff_l W v v q u t (seed.real Z)
  have eq : E'.val = E := by
    apply Z.1.eq_of_same_members
    intro z
    constructor
    · intro zE
      obtain ⟨y,ye,rfl⟩ := (e.full E' z).mp zE
      obtain ⟨yr,yp⟩ := (read y).mp ye
      have reals := Wadge.reflect_reals Z W (la_inner_l Z seed.transitive) (r:=seed.real Z) real
      obtain ⟨v',rh⟩ := reals
      have vv : v' = v := e.inj ((image_omega_kp_l e.map e.inj e.full W K rh.1).eq_l Z.1 real.1)
      subst v'
      exact (hit (fn0_of_function_l k ((rh.2 y).mp yr))).mp yp
    · intro ze
      obtain ⟨y,yr,rfl⟩ := (e.full (seed.real Z) z).mp (er z ze)
      obtain ⟨v',rh⟩ := Wadge.reflect_reals Z W (la_inner_l Z seed.transitive) (r:=seed.real Z) real
      have vv : v' = v := e.inj ((image_omega_kp_l e.map e.inj e.full W K rh.1).eq_l Z.1 real.1)
      subst v'
      exact e.mem.mpr ((read y).mpr ⟨yr,(hit (fn0_of_function_l k ((rh.2 y).mp yr))).mpr ze⟩)
  refine ⟨E',m,eq,rfl,om,q,u,t,hq,hu,tr,?_⟩
  intro y yf
  refine (hit yf).trans ?_
  exact eq.symm ▸ Iff.rfl

/-- Return a direct positive or negative tree with the strict inner bound
retained. The outer label ordinal need not be a cardinal. -/
theorem gh_direct_strict_tree_return
    (real : Baire_d J w R) (ad : AD_d J)
    (seed : Seed (M:=M) A R S) (rel : ThetaAt Z seed θ)
    {v : (relativeModel Z S).Domain} (hv : (relativeModel Z S).IsOmega v)
    (lt : M.mem α θ) (er : M.MemberSubset E R) (p : GhDirectOrdinalProjection Z w α E) :
    ∃ B m : (relativeModel Z S).Domain, B.val=E ∧ M.mem m.val θ ∧
      GhDirectOrdinalProjection (la_model_zf_l S Z seed.transitive) v m B := by
  obtain ⟨κ,kt,inf,inj⟩ := gh_direct_relative_alphabet_bound Z real seed rel lt
  obtain ⟨B,m,eq,km,_,tree⟩ := gh_direct_relative_tree_return Z real ad seed rel hv inf kt er
    (gh_direct_projection_alphabet_injection Z real.1 inj p)
  exact ⟨B,m,eq,km.symm ▸ kt,tree⟩

/-- Direct two-tree return with the literal original test and strict
bounds on both actual ordinal alphabets. -/
theorem gh_direct_two_trees_fixed_return {β : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J)
    (seed : Seed (M:=M) A R S) (rel : ThetaAt Z seed θ)
    (xr : M.mem x R) (fr : M.mem f R) (gr : M.mem g R)
    (er : M.MemberSubset E R) (cm : ∀ z, M.mem z B ↔ M.mem z R ∧ ¬ M.mem z E)
    (ok : GhFixedGoal (M:=M) x f g E R)
    (at' : M.mem α θ) (bt : M.mem β θ)
    (pos : GhDirectOrdinalProjection Z w α E) (neg : GhDirectOrdinalProjection Z w β B) :
    ∃ v y i j D C p q : (relativeModel Z S).Domain,
      v.val=w ∧ y.val=x ∧ i.val=f ∧ j.val=g ∧ D.val=E ∧
      M.mem p.val θ ∧ M.mem q.val θ ∧
      (∀ z, (relativeModel Z S).mem z C ↔ (relativeModel Z S).mem z (seed.real Z) ∧
        ¬ (relativeModel Z S).mem z D) ∧
      GhDirectOrdinalProjection (la_model_zf_l S Z seed.transitive) v p D ∧
      GhDirectOrdinalProjection (la_model_zf_l S Z seed.transitive) v q C ∧
      GhFixedGoal (M:=relativeModel Z S) y i j D (seed.real Z) := by
  let N := relativeModel Z S
  let W := la_model_zf_l S Z seed.transitive
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,
    (la_inner_l Z seed.transitive).full⟩
  let r := seed.real Z
  obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W (la_inner_l Z seed.transitive) (r:=r) real
  have ew := (image_omega_kp_l e.map e.inj e.full W K hv.1).eq_l Z.1 real.1
  have br : M.MemberSubset B R := fun z bz => ((cm z).mp bz).1
  obtain ⟨D,p,de,pt,hp⟩ := gh_direct_strict_tree_return Z real ad seed rel hv.1 at' er pos
  obtain ⟨C,q,cb,qt,hq⟩ := gh_direct_strict_tree_return Z real ad seed rel hv.1 bt br neg
  obtain ⟨y,_,hy⟩ := (e.full r x).mp xr
  obtain ⟨i,_,hi⟩ := (e.full r f).mp fr
  obtain ⟨j,_,hj⟩ := (e.full r g).mp gr
  refine ⟨v,y,i,j,D,C,p,q,ew,hy,hi,hj,de,pt,qt,?_,hp,hq,?_⟩
  · intro z
    change M.mem z.val C.val ↔ M.mem z.val R ∧ ¬ M.mem z.val D.val
    rw [cb,de]
    exact cm _
  · let args : Fin 3 → N.Domain := fun t => [y,i,j].get t
    have vs : e.map ∘ args = (fun t => [x,f,g].get t) := funext
      (Fin.cases hy (Fin.cases hi (Fin.cases hj (fun t => t.elim0))))
    have read := rt_truth_of_full_real_set e (A:=D) (R:=r) (ghTraceReal decode decode_closed) args
    rw [vs] at read
    apply read.mpr
    change GhFixedGoal (M:=M) x f g D.val R
    rw [de]
    exact ok

/-- A branch cover for a single actual projection. No transitive
carrier, choice of marked names, or larger membership graph is used. -/
def GhDirectSupportedProjection (w R E L P : M.Domain) : Prop :=
  M.MemberSubset P L ∧ ∃ Q H T, M.IsCartesianProduct J Q w L ∧ Fseq_space_d J w Q H ∧
    Tree_d (M:=M) H T ∧
    (∀ x, M.mem x R → Tp_projection_d J w w Q H T x → M.mem x E) ∧
    (∀ x, M.mem x E → GhDirectBoundedProjection Z w H T P x)

theorem gh_direct_supported_projection_recode
    (real : Baire_d J w R) (er : M.MemberSubset E R)
    (supp : GhDirectSupportedProjection Z w R E L P)
    (bound : M.CardinalLessOrEqual J P α) : GhDirectOrdinalProjection Z w α E := by
  obtain ⟨sub,Q,H,T,pair,space,tree,sound,cover⟩ := supp
  have law x : M.mem x E ↔ M.mem x R ∧ GhDirectBoundedProjection Z w H T P x :=
    ⟨fun xe => ⟨er x xe,cover x xe⟩,
      fun ⟨xr,hit⟩ => sound x xr (gh_direct_bounded_projection_up Z pair sub hit)⟩
  exact gh_direct_projection_alphabet_injection Z real.1 bound
    (gh_direct_bounded_projection_tree Z real pair space tree sub law)

theorem gh_direct_partition_two_trees_return {L' P' ρ h h' c : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J)
    (seed : Seed (M:=M) A R S) (rel : ThetaAt Z seed θ)
    (xr : M.mem x R) (fr : M.mem f R) (gr : M.mem g R)
    (er : M.MemberSubset E R) (cm : ∀ z, M.mem z B ↔ M.mem z R ∧ ¬ M.mem z E)
    (ok : GhFixedGoal (M:=M) x f g E R)
    (pos : GhDirectSupportedProjection Z w R E L P)
    (neg : GhDirectSupportedProjection Z w R B L' P')
    (ord : M.IsOrdinal ρ) (named : La_d S c)
    (cf : M.IsSetFunctionFromTo J c R ρ) (co : M.IsSetSurjectiveOnto J c R ρ)
    (names₁ : ∀ p, M.mem p P → ∃ a, M.mem a R ∧ Rd_entry_d a p h)
    (names₂ : ∀ p, M.mem p P' → ∃ a, M.mem a R ∧ Rd_entry_d a p h')
    (refines₁ : ∀ a b p p' i, Rd_entry_d a i c → Rd_entry_d b i c →
      Rd_entry_d a p h → Rd_entry_d b p' h → p = p')
    (refines₂ : ∀ a b p p' i, Rd_entry_d a i c → Rd_entry_d b i c →
      Rd_entry_d a p h' → Rd_entry_d b p' h' → p = p') :
    ∃ v y i j D C p q : (relativeModel Z S).Domain,
      v.val=w ∧ y.val=x ∧ i.val=f ∧ j.val=g ∧ D.val=E ∧
      M.mem p.val θ ∧ M.mem q.val θ ∧
      (∀ z, (relativeModel Z S).mem z C ↔ (relativeModel Z S).mem z (seed.real Z) ∧
        ¬ (relativeModel Z S).mem z D) ∧
      GhDirectOrdinalProjection (la_model_zf_l S Z seed.transitive) v p D ∧
      GhDirectOrdinalProjection (la_model_zf_l S Z seed.transitive) v q C ∧
      GhFixedGoal (M:=relativeModel Z S) y i j D (seed.real Z) := by
  obtain ⟨lt,hp⟩ := gh_relative_support_from_native_class_numbers Z seed rel ord named cf co
    names₁ refines₁
  obtain ⟨_,hn⟩ := gh_relative_support_from_native_class_numbers Z seed rel ord named cf co
    names₂ refines₂
  have br : M.MemberSubset B R := fun z bz => ((cm z).mp bz).1
  exact gh_direct_two_trees_fixed_return Z real ad seed rel xr fr gr er cm ok lt lt
    (gh_direct_supported_projection_recode Z real er pos hp)
    (gh_direct_supported_projection_recode Z real br neg hn)

#print axioms gh_direct_supported_projection_recode
#print axioms gh_direct_partition_two_trees_return
#print axioms gh_direct_strict_tree_return
#print axioms gh_direct_two_trees_fixed_return
end UltimateL.Intro.RankMarker
