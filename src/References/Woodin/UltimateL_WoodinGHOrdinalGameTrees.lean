import UltimateL_WoodinGHOrdinalGamePullback
import UltimateL_WoodinGHPackedLetters
import UltimateL_WoodinGHFiniteModulus

/-! Pull back the literal Suslin tree along an arbitrary continuous map on
ordinal plays. There is no uniform modulus, no choice of extensions along
a branch, and no assumption that the input alphabet is countable. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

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

#print axioms gh_ordinal_pullback_tree
#print axioms gh_ordinal_closed_lift
end UltimateL.Intro.RankMarker
