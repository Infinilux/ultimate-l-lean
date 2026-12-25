import UltimateL_WoodinDirectRelativeTwoTrees
import UltimateL_WoodinGHPackedLetters
import UltimateL_WoodinGHFiniteModulus
import UltimateL_WoodinSteelClassification
import UltimateL_SteelCofinalBuild

/-! In the original self-dual minimum case a single bounded outer tree
for either sign of a successful candidate suffices. The candidate need
not initially be named in N: first return the one tree, reconstruct the
candidate and transfer the exact fixed test, then use native minimality. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
open LargeCardinal Pmax FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

-- These local declarations isolate the ordinary continuous-pullback
-- argument from ordinal-game determinacy (not used in the one-sign result).
namespace DirectSignCore
/-- Equality of the two runs on the cylinder of length n. -/
set_predicate GhOrdinalPrefixAgree / ghOrdinalPrefixAgree_m (n U x y) in M using Z.1 :=
  ⟪∀ i ∈ n, ∀ v ∈ U, rd_entry0_sat_l(i,v,x) ↔ rd_entry0_sat_l(i,v,y)⟫

theorem ghOrdinalPrefixAgree_delta {d} (n U x y : Term d) :
    (ghOrdinalPrefixAgree_m n U x y).IsDelta0 :=
  .forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))

/-- F really is a function from the complete α-play space P to Baire space
R; at each play, each requested output prefix is forced by one input prefix. -/
set_predicate GhOrdinalContinuous / ghOrdinalContinuous_m (w α P R F) in M using Z.1 :=
  ⟪Fn0_d(P,R,F) ∧ ∀ x ∈ P, ∀ u ∈ R, rd_entry0_sat_l(x,u,F) → ∀ i ∈ w, ∃ n ∈ w,
    ∀ y ∈ P, GhOrdinalPrefixAgree(n,α,x,y) → ∀ v ∈ R, rd_entry0_sat_l(y,v,F) →
      GhOrdinalPrefixAgree(i,w,u,v)⟫

theorem ghOrdinalContinuous_delta {d} (w α P R F : Term d) :
    (ghOrdinalContinuous_m w α P R F).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.forallMem _ (.existsMem _ (.forallMem _ (.imp (ghOrdinalPrefixAgree_delta ..)
      (.forallMem _ (.imp (rd_entry0_delta_l ..) (ghOrdinalPrefixAgree_delta ..))))))))))

/-- A is the literal entire continuous preimage of B, not just a name
guaranteeing agreement for countably many tested runs. -/
set_predicate GhOrdinalPreimage / ghOrdinalPreimage_m (P B F A) in M using Z.1 :=
  ⟪A ⊆ P ∧ ∀ x ∈ P, x ∈ A ↔ ∃ v ∈ B, rd_entry0_sat_l(x,v,F)⟫

theorem ghOrdinalPreimage_delta {d} (P B F A : Term d) :
    (ghOrdinalPreimage_m P B F A).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.existsMem _ (rd_entry0_delta_l ..))))

include Z in
private theorem take_sub {n U s x y : M.Domain} (sf : Fn0_d n U s) (sx : M.MemberSubset s x)
    (ag : GhOrdinalPrefixAgree n U x y) : M.MemberSubset s y := by
  intro p ps
  obtain ⟨i,hi,v,hv,ip⟩ := sf.1 p ps
  obtain ⟨p',ip',py⟩ := (ag i hi v hv).mp ⟨p,ip,sx p ps⟩
  exact kpair_unique_l M Z.1 ip' ip ▸ py

include Z in
private theorem zip_left {A B n x y q : M.Domain} (xf : Fn0_d n A x) (yf : Fn0_d n B y)
    (z : Td_zip_d x y q) : M.IsLeftFunctionProjection J x q n A := by
  refine ⟨fn0_function_l K xf,fun i a => ⟨?_,?_⟩⟩
  · intro ia
    obtain ⟨c,_,ic⟩ := yf.2.1 i (xf.bound_l ia).1
    obtain ⟨u,pair⟩ := (J).total a c
    exact ⟨u,c,(z i u).mpr ⟨a,c,ia,ic,pair⟩,pair⟩
  · rintro ⟨u,c,iu,ac⟩
    obtain ⟨a',c',ia,_,pa⟩ := (z i u).mp iu
    exact (kpair_injective_l M pa ac).1 ▸ ia

private theorem move_agree {i v U n f g d : M.Domain} (f₀ : Fn0_d n U f) (g₀ : Fn0_d n U g)
    (h : Rd_entry_d i d f) (k : Rd_entry_d i d g) :
    Rd_entry_d i v f ↔ Rd_entry_d i v g := by
  constructor
  · intro iv
    exact (f₀.2.2 i (f₀.bound_l h).1 d (f₀.bound_l h).2 v (f₀.bound_l iv).2 h iv) ▸ k
  · intro iv
    exact (g₀.2.2 i (g₀.bound_l k).1 d (g₀.bound_l k).2 v (g₀.bound_l iv).2 k iv) ▸ h

private theorem zip_overlap {w n X U C x b z x' b' z' h : M.Domain}
    (fx : Fn0_d w X x) (fb : Fn0_d w U b) (fx' : Fn0_d w X x') (fb' : Fn0_d w U b')
    (z₀ : Td_zip_d x b z) (z₁ : Td_zip_d x' b' z') (hh : Fn0_d n C h)
    (hz : M.MemberSubset h z) (hz' : M.MemberSubset h z') :
    GhOrdinalPrefixAgree n X x x' ∧ GhOrdinalPrefixAgree n U b b' := by
  have both (i) (hi : M.mem i n) :
      (∀ v, Rd_entry_d i v x ↔ Rd_entry_d i v x') ∧ (∀ v, Rd_entry_d i v b ↔ Rd_entry_d i v b') := by
    obtain ⟨c,_,t,tc,oc⟩ := hh.2.1 i hi
    obtain ⟨a,d,ia,id,pa⟩ := (z₀ i c).mp ⟨t,tc,hz t oc⟩
    obtain ⟨a',d',ia',id',pa'⟩ := (z₁ i c).mp ⟨t,tc,hz' t oc⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pa pa'
    exact ⟨fun _ => move_agree fx fx' ia ia',fun _ => move_agree fb fb' id id'⟩
  exact ⟨fun i hi v _ => (both i hi).1 v,fun i hi v _ => (both i hi).2 v⟩

/-- A full paired path: x is the ordinal input, q carries both the
output real and the old Suslin witness. -/
set_predicate GhOrdinalLift / ghOrdinalLift_m (w α P R F Q H T x q) in M using J, Z.1 :=
  ⟪x ∈ P ∧ Fn0_d(w,Q,q) ∧ Branch_d(H,T,q) ∧ ∃ u ∈ R, rd_entry0_sat_l(x,u,F) ∧
    Formula.satisfies_isLeftFunctionProjection_iff(u,q,w,w)⟫

/-- A cylinder in the input/old-branch product is feasible if some actual
global lift extends it. -/
set_predicate GhOrdinalLiftNode / ghOrdinalLiftNode_m (w α P R F Q H T C h) in M using Z, J, Z.1 :=
  ⟪∃ x q z, GhOrdinalLift(w,α,P,R,F,Q,H,T,x,q) ∧ Fn0_d(w,C,z) ∧ Td_zip_d(x,q,z) ∧ h ⊆ z⟫

/-- If every finite prefix extends to a genuine good pair, the limit pair
is good. Continuity is used at the limit input with a modulus depending
on both the input and the output coordinate. -/
theorem gh_ordinal_closed_lift {w α P R F δ Q H T x q : M.Domain}
    (real : Baire_d J w R) (pair : M.IsCartesianProduct J Q w δ)
    (old : Fseq_space_d J w Q H) (cont : GhOrdinalContinuous w α P R F)
    (xp : M.mem x P) (qf : Fn0_d w Q q)
    (approx : ∀ n, M.mem n w → ∃ y b, GhOrdinalLift Z w α P R F Q H T y b ∧
      GhOrdinalPrefixAgree n α x y ∧ GhOrdinalPrefixAgree n Q q b) :
    GhOrdinalLift Z w α P R F Q H T x q := by
  have branch : Branch_d H T q := by
    intro s hs sq
    obtain ⟨n,nw,sf⟩ := (old s).mp hs
    obtain ⟨_,b,lb,_,same⟩ := approx n nw
    exact lb.2.2.1 s hs (take_sub Z (fn0_of_function_l K sf) sq same)
  obtain ⟨u,v,uf,vf,zip⟩ := gh_unpack Z pair qf
  have left := zip_left Z uf vf zip
  obtain ⟨out,ou,xo⟩ := cont.1.2.1 x xp
  have eq : out = u := by
    refine Fn0_d.ext_l Z.1 (fn0_of_function_l K ((real.2 out).mp ou)) uf ?_
    intro i iw
    obtain ⟨p,sp,pw⟩ := real.1.1.2 i iw
    obtain ⟨m,mw,modulus⟩ := cont.2 x xp out ou xo p pw
    obtain ⟨n,nw,mn,pn⟩ := gh_max_nat Z (real.1.isOrdinal K) mw pw
    obtain ⟨y,b,lb,xag,qag⟩ := approx n nw
    obtain ⟨v',vr,yv,lv⟩ := lb.2.2.2
    have oag := modulus y lb.1 (fun j jm => xag j (mn j jm)) v' vr yv
    obtain ⟨d,dw,od⟩ := ((real.2 out).mp ou).2.2 i iw
    have vd := (oag i sp.predecessor_mem d dw).mp od
    obtain ⟨t,a,it,ta⟩ := (lv.2 i d).mp vd
    have back := (qag i (pn i sp.predecessor_mem) t (lb.2.1.bound_l it).2).mpr it
    exact ⟨d,od,(left.2 i d).mpr ⟨t,a,back,ta⟩⟩
  exact ⟨xp,qf,branch,out,ou,xo,eq ▸ left⟩

/-- Actual tree on α × Q, where Q = ω × δ is the old ordinal-witness
letter together with its output digit. Its projection is exactly F⁻¹[B]. -/
theorem gh_ordinal_pullback_tree {w α P R F δ Q H T B A : M.Domain}
    (real : Baire_d J w R) (pfn : M.IsFunctionSpace J P w α)
    (cont : GhOrdinalContinuous w α P R F) (pre : GhOrdinalPreimage P B F A)
    (pair : M.IsCartesianProduct J Q w δ) (old : Fseq_space_d J w Q H)
    (projects : ∀ u, Fn0_d w w u → (Tp_projection_d J w w Q H T u ↔ M.mem u B)) :
    ∃ C S U, M.IsCartesianProduct J C α Q ∧ Fseq_space_d J w C S ∧ Tree_d S U ∧
      ∀ x, Fn0_d w α x → (Tp_projection_d J w α C S U x ↔ M.mem x A) := by
  obtain ⟨C,cc⟩ := ZF.exists_cartesianProduct Z J α Q
  obtain ⟨S,ss⟩ := ZF.fseq_space_exists_l J Z real.1 C
  obtainₛ U,nodes := ⟪h ∈ S | GhOrdinalLiftNode(w,α,P,R,F,Q,H,T,C,h)⟫ using J
  have ut : Tree_d S U := by
    refine ⟨fun h hu => ((nodes h).mp hu).1,?_⟩
    intro h hu h' hs' sub
    obtain ⟨_,x,q,z,lift,zf,z0,hz⟩ := (nodes h).mp hu
    exact (nodes h').mpr ⟨hs',x,q,z,lift,zf,z0,fun a ha => hz a (sub a ha)⟩
  refine ⟨C,S,U,cc,ss,ut,?_⟩
  intro x xf
  have xp := (pfn x).mpr (fn0_function_l K xf)
  constructor
  · rintro ⟨z,zf,zb,left⟩
    obtain ⟨x',q,xf',qf,zip⟩ := gh_unpack Z cc (fn0_of_function_l K zf)
    have l' := zip_left Z xf' qf zip
    obtain rfl : x = x' := by
      apply Fn0_d.ext_l Z.1 xf xf'
      intro i hi
      obtain ⟨a,_,ia⟩ := xf.2.1 i hi
      exact ⟨a,ia,(l'.2 i a).mpr ((left.2 i a).mp ia)⟩
    have approx (n) (nw : M.mem n w) : ∃ y b, GhOrdinalLift Z w α P R F Q H T y b ∧
        GhOrdinalPrefixAgree n α x y ∧ GhOrdinalPrefixAgree n Q q b := by
      obtain ⟨h,hf,cut,_⟩ := ds_prefix_l J Z real.1 zf nw
      have sub := (ds_restrict_iff_l J hf zf.1).mp cut
      obtain ⟨_,y,b,z',good,_,zip',sub'⟩ := (nodes h).mp (zb h ((ss h).mpr ⟨n,nw,hf⟩) sub)
      exact ⟨y,b,good,zip_overlap xf qf (fn0_of_function_l K ((pfn y).mp good.1)) good.2.1
        zip zip' (fn0_of_function_l K hf) sub sub'⟩
    obtain ⟨_,_,qb,u,ur,xu,qu⟩ := gh_ordinal_closed_lift Z real pair old cont xp qf approx
    exact (pre.2 x xp).mpr ⟨u,(projects u (fn0_of_function_l K ((real.2 u).mp ur))).mp
      ⟨q,fn0_function_l K qf,qb,qu⟩,xu⟩
  · intro xa
    obtain ⟨u,ub,xu⟩ := (pre.2 x xp).mp xa
    have ur := (cont.1.bound_l xu).2
    obtain ⟨q,qf,qb,qu⟩ := (projects u (fn0_of_function_l K ((real.2 u).mp ur))).mpr ub
    obtain ⟨z,zf,zip⟩ := td_zip_exists_l Z cc xf (fn0_of_function_l K qf)
    refine ⟨z,fn0_function_l K zf,fun h hs sub => (nodes h).mpr
      ⟨hs,x,q,z,⟨xp,fn0_of_function_l K qf,qb,u,ur,xu,qu⟩,zf,zip,sub⟩,zip_left Z xf (fn0_of_function_l K qf) zip⟩

end DirectSignCore
open DirectSignCore

private theorem mh_cont {w R F : M.Domain} (real : Baire_d J w R)
    (map : Map (M:=M) w R F) : GhOrdinalContinuous w w R R F := by
  refine ⟨map.1,?_⟩
  intro a ar b br ab i iw
  obtain ⟨n,nw,mod⟩ := prefix_modulus Z real map ar br ab i iw
  refine ⟨n,nw,?_⟩
  intro c cr agree d dr cd
  have short : Initial (M:=M) n a c := fun k kn v kv =>
    (agree k kn v (((real.2 a).mp ar).output_mem_of_pairMember kv)).mp kv
  have near := mod c cr d dr cd short
  intro k ki v _
  refine ⟨near k ki v,fun kv => ?_⟩
  obtain ⟨u,_,ku⟩ := ((real.2 b).mp br).2.2 k (real.1.transitive K i iw k ki)
  exact (((real.2 d).mp dr).1.2 k u v (near k ki u ku) kv) ▸ ku

theorem gh_direct_pullback_same_cardinal {w R κ E B : M.Domain}
    (real : Baire_d J w R) (inf : M.IsInfiniteCardinal J w κ)
    (er : M.MemberSubset E R) (r : Reduces (M:=M) w R E B)
    (tree : GhDirectOrdinalProjection Z w κ B) : GhDirectOrdinalProjection Z w κ E := by
  obtain ⟨F,map,rd⟩ := r
  have pre : GhOrdinalPreimage (M:=M) R B F E := by
    refine ⟨er,?_⟩
    intro x xr
    constructor
    · intro xe
      obtain ⟨y,yr,xy⟩ := map.1.2.1 x xr
      exact ⟨y,(rd x xr y yr xy).mp xe,xy⟩
    · rintro ⟨y,yb,xy⟩
      exact (rd x xr y (map.1.bound_l xy).2 xy).mpr yb
  obtain ⟨Q,H,T,pair,space,_,law⟩ := tree
  obtain ⟨P,G,U,prod,fs,ut,proj⟩ := gh_ordinal_pullback_tree Z real real.2 (mh_cont Z real map) pre pair space law
  obtain ⟨id,iid,_⟩ := ZF.exists_identityBijection Z J κ
  have qle := ZF.infinite_product_l J Z real.1 inf inf.2 ⟨id,iid⟩ pair
  have qtree : GhDirectOrdinalProjection Z w Q E := ⟨P,G,U,prod,fs,ut,proj⟩
  exact gh_direct_projection_alphabet_injection Z real.1
    qle qtree

/-- Positive and negative trees for the native self-dual minimum,
both on the same cardinal alphabet as the candidate's single tree. -/
theorem gh_direct_both_from_one_native_sign {w R κ E A B : M.Domain}
    (real : Baire_d J w R) (inf : M.IsInfiniteCardinal J w κ)
    (er : M.MemberSubset E R)
    (self : FlipReduces (M:=M) w R E E) (least : EitherReduces (M:=M) w R E A)
    (positive : A = B ∨ Cm_d R A B)
    (tree : GhDirectOrdinalProjection Z w κ B) :
    ∃ C, Cm_d R E C ∧ GhDirectOrdinalProjection Z w κ E ∧ GhDirectOrdinalProjection Z w κ C := by
  have toB : Reduces (M:=M) w R E B := by
    rcases positive with eq|cm
    · subst B
      exact least.elim id (fun red => flip_trans_flip Z real self red)
    · have reduceFlip (f : FlipReduces (M:=M) w R E A) : Reduces (M:=M) w R E B :=
        reduces_of_flip_compl f (fun y yr => (cm y).trans (and_iff_right yr))
      exact least.elim (fun red => reduceFlip (flip_trans_reduces Z real self red)) reduceFlip
  obtain ⟨C,cm⟩ := cm_exists_l K R E
  have toE : Reduces (M:=M) w R C E := by
    obtain ⟨h,map,law⟩ := self
    refine ⟨h,map,?_⟩
    intro x xr y yr xy
    exact ((cm x).trans (and_iff_right xr)).trans
      ((not_congr (law x xr y yr xy)).trans Classical.not_not)
  exact ⟨C,cm,gh_direct_pullback_same_cardinal Z real inf er toB tree,
    gh_direct_pullback_same_cardinal Z real inf (fun x xC => ((cm x).mp xC).1)
      (reduces_trans Z real toE toB) tree⟩

private theorem native_cardinal_tree {w R A S θ B α : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (seed : Seed (M:=M) A R S)
    (rel : ThetaAt Z seed θ) {v : (relativeModel Z S).Domain}
    (low : Baire_d (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z seed.transitive))) v (seed.real Z))
    (br : M.MemberSubset B R) (small : M.mem α θ) (tree : GhDirectOrdinalProjection Z w α B) :
    ∃ C p : (relativeModel Z S).Domain, C.val=B ∧ M.mem p.val θ ∧
      (relativeModel Z S).IsInfiniteCardinal
        (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z seed.transitive))) v p ∧
      GhDirectOrdinalProjection (la_model_zf_l S Z seed.transitive) v p C := by
  let N := relativeModel Z S
  let W := la_model_zf_l S Z seed.transitive
  let k := ZF.modelsKP W
  let I := kp_pair_l k
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,
    (la_inner_l Z seed.transitive).full⟩
  obtain ⟨κ,kt,inf,inj⟩ := gh_direct_relative_alphabet_bound Z real seed rel small
  obtain ⟨C,p,cB,pk,po,pt⟩ := gh_direct_relative_tree_return Z real ad seed rel low.1 inf kt br
    (gh_direct_projection_alphabet_injection Z real.1 inj tree)
  have projCard : M.IsCardinal J p.val := pk.symm ▸ inf.1
  have lowCard : N.IsCardinal I p :=
    KP.kp_cardinal_reflect_l k K e.map e.inj e.full projCard
  have lowInf : N.IsInfiniteCardinal I v p := by
    refine ⟨lowCard,ZF.exists_inclusionInjection W I ?_⟩
    have vw := (image_omega_kp_l e.map e.inj e.full W K low.1).eq_l Z.1 real.1
    have sub : M.MemberSubset w κ := by
      rcases KP.ordinal_trichotomy_l K (real.1.isOrdinal K) inf.1.1 with eq|lt|gt
      · exact eq ▸ fun _ => id
      · exact inf.1.1.transitive.memberSubset lt
      · exact False.elim ((ZF.omega_cardinal_l J Z real.1).2 κ gt
          (ZF.equinumerous_of_cardinalLessOrEqual Z J
            (ZF.exists_inclusionInjection Z J ((real.1.isOrdinal K).transitive.memberSubset gt)) inf.2))
    intro b bv
    have bp : M.mem b.val p.val := pk.symm ▸ sub b.val (vw ▸ e.mem.mpr bv)
    exact e.mem.mp bp
  have pt' : M.mem p.val θ := pk.symm ▸ kt
  exact ⟨C,p,cB,pt',lowInf,pt⟩

set_option maxHeartbeats 1600000 in
theorem gh_direct_fixed_minimum_one_sign_return
    {w R A S θ Y B α : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (seed : Seed (M:=M) A R S)
    (rel : ThetaAt Z seed θ)
    {v x f g E : (relativeModel Z S).Domain}
    (low : Baire_d (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z seed.transitive))) v (seed.real Z))
    (er : (relativeModel Z S).MemberSubset E (seed.real Z))
    (original : GhFixedGoal (M:=relativeModel Z S) x f g E (seed.real Z))
    (self : FlipReduces (M:=relativeModel Z S) v (seed.real Z) E E)
    (least : ∀ C : (relativeModel Z S).Domain, (relativeModel Z S).MemberSubset C (seed.real Z) →
      GhFixedGoal (M:=relativeModel Z S) x f g C (seed.real Z) →
        EitherReduces (M:=relativeModel Z S) v (seed.real Z) E C)
    (pass : GhFixedGoal (M:=M) x.val f.val g.val Y R)
    (yr_outer : M.MemberSubset Y R) (br : M.MemberSubset B R)
    (sign : Y = B ∨ Cm_d R Y B)
    (small : M.mem α θ) (tree : GhDirectOrdinalProjection Z w α B) :
    ∃ C p : (relativeModel Z S).Domain, M.mem p.val θ ∧
      Cm_d (seed.real Z) E C ∧
      GhDirectOrdinalProjection (la_model_zf_l S Z seed.transitive) v p E ∧
      GhDirectOrdinalProjection (la_model_zf_l S Z seed.transitive) v p C ∧
      GhFixedGoal (M:=relativeModel Z S) x f g E (seed.real Z) := by
  let N := relativeModel Z S
  let W := la_model_zf_l S Z seed.transitive
  let k := ZF.modelsKP W
  let I := kp_pair_l k
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,
    (la_inner_l Z seed.transitive).full⟩
  let r := seed.real Z
  obtain ⟨C,p,cB,pt',lowInf,pt⟩ := native_cardinal_tree Z real ad seed rel low br small tree
  obtain ⟨Y',eq,yr,cs⟩ : ∃ Y' : N.Domain, Y'.val=Y ∧ N.MemberSubset Y' r ∧
      (Y'=C ∨ Cm_d r Y' C) := by
    rcases sign with eq|cm
    · exact ⟨C,cB.trans eq.symm,fun z hz => e.mem.mp (br z.val (cB ▸ e.mem.mpr hz)),.inl rfl⟩
    · obtainₛ Y',read := ⟪z ∈ r | z ∉ C⟫ using I
      have yr : N.MemberSubset Y' r := fun z h => ((read z).mp h).1
      have eq : Y'.val=Y := by
        apply Z.1.eq_of_same_members
        intro z
        constructor
        · intro zy
          obtain ⟨b,by',rfl⟩ := (e.full Y' z).mp zy
          obtain ⟨br',no⟩ := (read b).mp by'
          apply Classical.byContradiction
          intro ny
          have bC : M.mem b.val C.val := cB.symm ▸ (cm b.val).mpr ⟨e.mem.mpr br',ny⟩
          exact no (e.mem.mp bC)
        · intro zy
          have hi : M.mem z R := by
            -- A successful witness is required to be a real set in this sign case.
            exact yr_outer z zy
          obtain ⟨b,br',rfl⟩ := (e.full r z).mp hi
          exact e.mem.mpr ((read b).mpr ⟨br',fun bc =>
            ((cm b.val).mp (cB ▸ e.mem.mpr bc)).2 zy⟩)
      refine ⟨Y',eq,yr,.inr ?_⟩
      intro z
      exact ⟨fun cz => ⟨e.mem.mp (br z.val (cB ▸ e.mem.mpr cz)),fun yz => ((read z).mp yz).2 cz⟩,
        fun ⟨zr,zy⟩ => Classical.byContradiction fun cz => zy ((read z).mpr ⟨zr,cz⟩)⟩
  have fixed : GhFixedGoal (M:=N) x f g Y' r := by
    let args : Fin 3 → N.Domain := fun t => [x,f,g].get t
    have vs : e.map ∘ args = (fun t => [x.val,f.val,g.val].get t) := funext
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
    have read := rt_truth_of_full_real_set e (A:=Y') (R:=r) (ghTraceReal decode decode_closed) args
    rw [vs] at read
    apply read.mpr
    change GhFixedGoal (M:=M) x.val f.val g.val Y'.val R
    rw [eq]
    exact pass
  obtain ⟨B',bc,ept,bpt⟩ := gh_direct_both_from_one_native_sign W low lowInf er self (least Y' yr fixed) cs pt
  exact ⟨B',p,pt',bc,ept,bpt,original⟩

/-- The outer target need not pass the test. Any real set of at least
the original signed degree with one bounded outer tree suffices.
The reduction itself descends only *after* the target returns. -/
theorem gh_direct_high_projection_one_sign_return
    {w R A S θ B α : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (seed : Seed (M:=M) A R S)
    (rel : ThetaAt Z seed θ)
    {v x f g E : (relativeModel Z S).Domain}
    (low : Baire_d (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z seed.transitive))) v (seed.real Z))
    (er : (relativeModel Z S).MemberSubset E (seed.real Z))
    (original : GhFixedGoal (M:=relativeModel Z S) x f g E (seed.real Z))
    (self : FlipReduces (M:=relativeModel Z S) v (seed.real Z) E E)
    (high : EitherReduces (M:=M) w R E.val B)
    (br : M.MemberSubset B R) (small : M.mem α θ) (tree : GhDirectOrdinalProjection Z w α B) :
    ∃ C p : (relativeModel Z S).Domain, M.mem p.val θ ∧
      Cm_d (seed.real Z) E C ∧
      GhDirectOrdinalProjection (la_model_zf_l S Z seed.transitive) v p E ∧
      GhDirectOrdinalProjection (la_model_zf_l S Z seed.transitive) v p C ∧
      GhFixedGoal (M:=relativeModel Z S) x f g E (seed.real Z) := by
  let W := la_model_zf_l S Z seed.transitive
  let e : FullMap (relativeModel Z S) M := ⟨Subtype.val,
    (la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  obtain ⟨C,p,cB,pt,inf,t⟩ := native_cardinal_tree Z real ad seed rel low br small tree
  obtain rfl : w=e.map v := ((image_omega_kp_l e.map e.inj e.full W K low.1).eq_l Z.1 real.1).symm
  have big : Baire_d J (e.map v) (e.map (seed.real Z)) := real
  have up : EitherReduces (M:=M) (e.map v) (e.map (seed.real Z)) (e.map E) (e.map C) := by
    change EitherReduces (M:=M) (e.map v) R E.val C.val
    rwa [cB]
  have down : EitherReduces (M:=relativeModel Z S) v (seed.real Z) E C := by
    rcases up with pos|⟨h,map,law⟩
    · exact .inl ((reduces_iff_same_reals Z W e low big).mpr pos)
    · obtain ⟨g,gm,read⟩ := map_down Z W e low big map
      exact .inr ⟨g,gm,fun x xr y yr xy => e.mem.symm.trans
        ((law _ (e.mem.mpr xr) _ (e.mem.mpr yr) ((read x xr y yr).mp xy)).trans (not_congr e.mem))⟩
  obtain ⟨B',bc,ep,bp⟩ := gh_direct_both_from_one_native_sign W low inf er self down (.inl rfl) t
  exact ⟨B',p,pt,bc,ep,bp,original⟩

#print axioms gh_direct_high_projection_one_sign_return
#print axioms gh_direct_pullback_same_cardinal
#print axioms gh_direct_both_from_one_native_sign
#print axioms gh_direct_fixed_minimum_one_sign_return
end UltimateL.Intro.RankMarker
