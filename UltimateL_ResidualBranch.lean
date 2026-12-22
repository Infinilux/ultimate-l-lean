import UltimateL_DenseDecisions

/-!
# Reconstructing an internal branch at a residual point

Compatible decisions for the same name agree, since a single generic
can contain both conditions. For any point in all the dense opens the
union of all its local decisions is a branch in the ground model. We
recover its first projection coordinate by coordinate using continuity.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v
variable {M : Structure.{u}} {w R X τ P U f Y F T S μ x : M.Domain}
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate LocalValue / localValue_m (X P U μ F T S x i y) in M using Z :=
  ⟪∃ p ∈ P, x ∈ p ∧ ∃ s ∈ F, EitherDecision(X,P,U,μ,F,T,S,p,s) ∧ rd_entry0_sat_l(i,y,s)⟫

variable (o : OpenPoset (M := M) X τ P U)
  (count : ∃ enum : Nat → M.Domain, Function.Surjective enum)
  (hw : M.IsOmega w) (space : Fseq_space_d I w Y F)
  (unif : UniformBranch Z o w R f Y F T S μ)
  (localSeq : ∀ n, M.mem n w → ∃ p, M.mem p P ∧ M.mem x p ∧ AtLength (M := M) X P U μ Y F T S p n)

section Generic
variable {G} (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
variable (e : FullMap M E)
    (check : ∀ a t, Check_d M X a t → Qval_d M P U P G t (e.map a))
    {q : E.Domain} (value : Qval_d M P U P G μ q)
include o g check value

theorem segment_sub {p s} (gp : G p) (d : EitherDecision (M := M) X P U μ F T S p s) :
    E.MemberSubset (e.map s) q :=
  d.elim (fun left => (read_decision Z o g e check value gp left).2)
    (fun right => (read_decision Z o g e check value gp right).2)

theorem segment_value {p s i y} (gp : G p)
    (d : EitherDecision (M := M) X P U μ F T S p s) (ij : Rd_entry_d (M := M) i y s) :
    Rd_entry_d (M := E) (e.map i) (e.map y) q := by
  obtain ⟨a,pair,mem⟩ := ij
  exact ⟨e.map a,image_kpair_l e.map e.full pair,
    segment_sub Z o g e check value gp d _ ((e.full s _).mpr ⟨a,mem,rfl⟩)⟩
end Generic

include count unif in
theorem local_value_unique {i y z}
    (a : LocalValue (M := M) X P U μ F T S x i y)
    (b : LocalValue (M := M) X P U μ F T S x i z) : y = z := by
  obtain ⟨p,hp,xp,s,_,d,iy⟩ := a
  obtain ⟨r,hr,xr,t,_,d',iz⟩ := b
  obtain ⟨G,g,gp,gr⟩ := o.compatible Z count hp hr xp xr
  obtain ⟨e,_,q,ck,_,v,fn,_⟩ := unif G g
  have fq := fn0_function_l (ZF.modelsKP (preserves_zf_l (o.cond Z) Z g)) fn
  exact e.inj (fq.1.2 (e.map i) (e.map y) (e.map z)
    (segment_value Z o g e ck v gp d iy) (segment_value Z o g e ck v gr d' iz))

include hw localSeq count unif in
theorem join_values :
    ∃ h, M.IsSetFunctionFromTo I h w Y ∧ ∀ i y,
      Rd_entry_d (M := M) i y h ↔ M.mem i w ∧ LocalValue (M := M) X P U μ F T S x i y := by
  obtainₛ (point) h,fn,read := ⟪i ∈ w ↦ y ∈ Y | LocalValue(X,P,U,μ,F,T,S,x,i,y)⟫ using (I)
  case value =>
    intro i hi
    obtain ⟨n,succ,hn⟩ := hw.1.2 i hi
    obtain ⟨p,hp,xp,s,sF,fs,d⟩ := localSeq n hn
    have inside := (succ i).mpr (.inr (fun _ => Iff.rfl))
    obtain ⟨y,hy,iy⟩ := fs.2.1 i inside
    have a : LocalValue (M := M) X P U μ F T S x i y := ⟨p,hp,xp,s,sF,d,iy⟩
    exact ⟨y,hy,a,fun _ b => local_value_unique Z o count unif a b⟩
  exact ⟨h,fn,read⟩

section Join
variable {h D : M.Domain} (fn : M.IsSetFunctionFromTo I h w Y)
    (read : ∀ i y, Rd_entry_d (M := M) i y h ↔ M.mem i w ∧
      LocalValue (M := M) X P U μ F T S x i y)
    (pos : ∀ z, M.mem z D ↔ ∃ p, M.mem p P ∧ M.mem z p ∧
      ∃ s, M.mem s F ∧ Decides (M := M) X P U μ F T p s)

include Z hw read in
theorem join_sub {n p s} (hn : M.mem n w) (hp : M.mem p P) (xp : M.mem x p)
    (sf : M.mem s F) (fs : Fn0_d (M := M) n Y s)
    (d : EitherDecision (M := M) X P U μ F T S p s) :
    M.MemberSubset s h := by
  intro a ha
  obtain ⟨i,hi,y,_,pair⟩ := fs.1 a ha
  have iw := (hw.transitive (ZF.modelsKP Z)).memberSubset hn i hi
  obtain ⟨b,hb,bh⟩ := (read i y).mpr ⟨iw,p,hp,xp,s,sf,d,a,pair,ha⟩
  exact (I.unique hb pair) ▸ bh

include hw space localSeq unif count fn read pos in
theorem joined_left (xd : M.mem x D) : Branch_d (M := M) F T h := by
  obtain ⟨p,hp,xp,_,_,d⟩ := (pos x).mp xd
  apply (tree_branch_l I Z hw space fn).mpr
  intro n hn
  obtain ⟨r,hr,xr,s,sf,fs,k⟩ := localSeq n hn
  obtain ⟨G,g,gp,gr⟩ := o.compatible Z count hp hr xp xr
  obtain ⟨e,_,q,ck,_,v,_⟩ := unif G g
  have br := (read_decision Z o g e ck v gp d).1
  have sub := segment_sub Z o g e ck v gr k
  have st : M.mem s T := (image_member_l e.map e.inj e.full).mp
    (br (e.map s) ((e.full F _).mpr ⟨s,sf,rfl⟩) sub)
  exact ⟨s,st,(ds_restrict_iff_l I (fn0_function_l (ZF.modelsKP Z) fs) fn.1).mpr
    (join_sub Z hw read hn hr xr sf fs k)⟩

include hw space localSeq unif count fn read pos in
theorem joined_right (xd : ¬ M.mem x D) : Branch_d (M := M) F S h := by
  apply (tree_branch_l I Z hw space fn).mpr
  intro n hn
  obtain ⟨r,hr,xr,s,sf,fs,k⟩ := localSeq n hn
  obtain ⟨G,g,gr,_⟩ := o.compatible Z count hr hr xr xr
  obtain ⟨e,_,q,ck,_,v,_⟩ := unif G g
  have d : Decides (M := M) X P U μ F S r s :=
    k.resolve_left (fun left => xd ((pos x).mpr ⟨r,hr,xr,s,sf,left⟩))
  obtain ⟨br,sub⟩ := read_decision Z o g e ck v gr d
  have st : M.mem s S := (image_member_l e.map e.inj e.full).mp
    (br (e.map s) ((e.full F _).mpr ⟨s,sf,rfl⟩) sub)
  exact ⟨s,st,(ds_restrict_iff_l I (fn0_function_l (ZF.modelsKP Z) fs) fn.1).mpr
    (join_sub Z hw read hn hr xr sf fs k)⟩

include count unif fn read in
theorem joined_projection {r H} (reals : Baire_d I w R)
    (cont : Continuous (M := M) w R X τ f) (alphabet : M.IsCartesianProduct I Y w H)
    (hr : M.mem r R) (xr : Rd_entry_d (M := M) x r f) :
    M.IsLeftFunctionProjection I r h w w := by
  have fr := (reals.2 r).mp hr
  have eq {i j y z k} (ij : M.PairMember I i j r) (iy : M.PairMember I i y h)
      (pair : I.Codes y k z) : j = k := by
    obtain ⟨hi,p,hp,xp,s,_,d,edge⟩ := (read i y).mp iy
    have hj := fr.output_mem_of_pairMember ij
    obtain ⟨a,ha,xa,_,c⟩ := o.shrink cont hp xp hr xr hi hj ij
    obtain ⟨G,g,gp,ga⟩ := o.compatible Z count hp ha xp xa
    obtain ⟨e,B,q,ck,gh,v,_,_,b,sel,proj⟩ := unif G g
    have W := preserves_zf_l (o.cond Z) Z g
    have yi := segment_value Z o g e ck v gp d edge
    have ej := (sel.2 _ ((e.full w _).mpr ⟨i,hi,rfl⟩) _ ((e.full w _).mpr ⟨j,hj,rfl⟩)).mpr
      ⟨e.map a,(gh _).mpr ⟨a,ga,rfl⟩,(constant_map Z W e).mpr c⟩
    have ek := (proj.2 (e.map i) (e.map k)).mpr
      ⟨e.map y,e.map z,yi,image_kpair_l e.map e.full pair⟩
    exact e.inj (proj.1.1.2 _ _ _ ej ek)
  refine ⟨fr,fun i j => ⟨?_,?_⟩⟩
  · intro ij
    obtain ⟨y,hy,iy⟩ := fn.2.2 i (fr.input_mem_of_pairMember ij)
    obtain ⟨k,_,z,_,pair⟩ := (alphabet y).mp hy
    exact ⟨y,z,iy,(eq ij iy pair).symm ▸ pair⟩
  · rintro ⟨y,z,iy,pair⟩
    obtain ⟨k,_,ik⟩ := fr.2.2 i (fn.input_mem_of_pairMember iy)
    exact (eq ik iy pair) ▸ ik

end Join

include count unif space in
/-- The ground-model residual-set certificate, with the actual preimage
under f on the right. -/
theorem residual_certificate {A H} (reals : Baire_d I w R)
    (cont : Continuous (M := M) w R X τ f) (alphabet : M.IsCartesianProduct I Y w H)
    (pair : ∀ r, Fn0_d w w r →
      (Tp_projection_d I w w Y F T r ↔ M.mem r A) ∧
      (Tp_projection_d I w w Y F S r ↔ ¬ M.mem r A)) :
    ∃ B, BaireCertificate (M := M) w R A X τ f B := by
  obtain ⟨D,hD,pos⟩ := left_open Z o μ F T
  obtain ⟨B,dense,seq⟩ := residual_sequence Z o count reals.1 space unif
  refine ⟨B,dense,D,hD,?_⟩
  intro a ha res
  have cuts := seq a res
  obtain ⟨h,fn,read⟩ := join_values Z o count reals.1 unif cuts
  constructor
  · intro ad
    obtain ⟨r,hr,ar⟩ := cont.1.2.1 a ha
    have left := joined_left Z o count reals.1 space unif cuts fn read pos ad
    have proj := joined_projection Z o count unif fn read reals cont alphabet hr ar
    exact ⟨r,hr,ar,(pair r (fn0_of_function_l (ZF.modelsKP Z) proj.1)).1.mp ⟨h,fn,left,proj⟩⟩
  · rintro ⟨r,hr,ar,ra⟩
    apply Classical.byContradiction
    intro ad
    have right := joined_right Z o count reals.1 space unif cuts fn read pos ad
    have proj := joined_projection Z o count unif fn read reals cont alphabet hr ar
    exact (pair r (fn0_of_function_l (ZF.modelsKP Z) proj.1)).2.mp ⟨h,fn,right,proj⟩ ra

include count in
/-- The forcing/tree criterion implies the topological condition.
This countable-model proof makes no assumption of transitivity. -/
theorem tree_top_countable (C : M.Models ZFC) {A}
    (reals : Baire_d I w R) (tree : TreeUB Z w A) : UniversalBaire (M := M) w R A := by
  intro X' T' f' top cont
  by_cases ne : ∃ a, M.mem a X'
  · obtain ⟨P',U',ord⟩ := open_poset Z top
    obtain ⟨H',Y',F',T₁,T₂,_,alphabet,words,_,_,pair,cover⟩ := tree P' U' (ord.cond Z)
    obtain ⟨μ',_,branch⟩ := branch_name Z ord C ne cont reals cover
    exact residual_certificate Z ord count words branch reals cont alphabet pair
  · exact empty_baire Z w R A f' top ne



section Reflection

set_predicate TreeTop / treeTop_m (a:3) bound in M using Z, Z.1, I
    satisfies treeTop_sat_l :=
  ⟪baire_sat_l(a[0] ,a[1]) → treeUB_sat_l(a[0] ,a[2]) → UniversalBaire(a[0] ,a[1] ,a[2])⟫

/-- Feng–Magidor–Woodin, Theorem 3.2, tree-to-topology direction for
an arbitrary model of ZFC. Only the proof, not the statement, uses
a countable elementary model. -/
theorem tree_top (C : M.Models ZFC) {A}
    (reals : Baire_d I w R) (tree : TreeUB Z w A) : UniversalBaire (M := M) w R A := by
  let ρ : Env M 3 := ⟨fun i => [w,R,A].get i,fun _ => w⟩
  obtain ⟨N,_,theories,η,tr,cnt⟩ := FirstOrderSemantics.countable_env_l M Z.1 ρ
  have CN := (theories ZFC).mpr C
  have ZN := ZFC.models_zf_l CN
  have reflects := (treeTop_sat_l Z ρ).symm.trans
    ((tr treeTop_m treeTop_m_freeClosed).trans (treeTop_sat_l ZN η))
  exact reflects.mpr (fun hr ht => tree_top_countable ZN cnt CN hr ht) reals tree

end Reflection

end UltimateL.Sealing

