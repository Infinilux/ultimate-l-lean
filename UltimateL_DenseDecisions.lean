import UltimateL_BranchName

/-!
# Dense open decisions of finite branch segments

All definitions live over the ground model, including the decision
relation. A fixed anchor X is used even for stronger deciding conditions.
A decision records both the tree containing the generic branch and a
ground-model initial segment. The resulting sequence of dense opens
is an element of the ground model, not an external countable list.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u v
variable {M : Structure.{u}} {w R X τ P U f Y F T S μ : M.Domain}

section Syntax
variable (Z : M.Models ZF)

set_predicate HasSegment / hasSegment_m (a:4) bound in M satisfies hasSegment_sat_l :=
  ⟪branch_sat_l(a[1] ,a[2] ,a[0]) ∧ a[3] ⊆ a[0]⟫

attribute [local simp] hasSegment_m_freeClosed in
set_predicate Decides / decides_m (X P U μ F L p s) in M using
    hasSegment_m, hasSegment_m_freeClosed, Z.1, Z satisfies decides_sat_l :=
  ⟪∃ b ∈ P, p ⊆ b ∧ (∃ a:4, Formula.satisfies_extensionalEq_iff_eq(a[0] ,μ) ∧
    check_sat_l(X,F,a[1]) ∧ check_sat_l(X,L,a[2]) ∧ check_sat_l(X,s,a[3]) ∧
    force_at_anchor_sat_l(a,P,U,P,b,X))⟫
end Syntax

section Quotient
variable (Z : M.Models ZF) (o : OpenPoset (M := M) X τ P U)
    {G : M.Domain → Prop} (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "W" => preserves_zf_l (o.cond Z) Z g
variable (e : FullMap M E)
    (check : ∀ a t, Check_d M X a t → Qval_d M P U P G t (e.map a))
    {q : E.Domain} (value : Qval_d M P U P G μ q)

include o g check value

/-- Read both the sign and the segment in an accepting extension. -/
theorem read_decision {L p s} (gp : G p)
    (d : Decides (M := M) X P U μ F L p s) :
    Branch_d (M := E) (e.map F) (e.map L) q ∧ E.MemberSubset (e.map s) q := by
  obtain ⟨b,hb,sub,a,eq,cF,cL,cs,force⟩ := d
  have gb := g.upward p b gp hb ((o.order p b).mpr ⟨(g.proper p gp).1,hb,sub⟩)
  let η : Env E 4 := ⟨fun i => [q,e.map F,e.map L,e.map s].get i, fun _ => e.map X⟩
  have v₀ : Qval_d M P U P G (a 0) q := eq.symm ▸ value
  have vals : ∀ i, Qval_d M P U P G (a i) (η.bound i) :=
    Fin.cases v₀ (Fin.cases (check F _ cF) (Fin.cases (check L _ cL)
      (Fin.cases (check s _ cs) (fun i => Fin.elim0 i))))
  exact (hasSegment_sat_l η).mp ((forcing_closed_truth_l Z (o.cond Z) g hasSegment_m
    hasSegment_m_freeClosed ⟨a,fun _ => X⟩ η vals).mp ⟨b,gb,force⟩)

/-- The converse uses truth and directedness, not external forcing
completeness. We only need a decision at some stronger condition. -/
theorem make_decision {L p s} (gp : G p)
    (br : Branch_d (M := E) (e.map F) (e.map L) q) (sub : E.MemberSubset (e.map s) q) :
    ∃ d, M.mem d P ∧ M.MemberSubset d p ∧ Decides (M := M) X P U μ F L d s := by
  have hx := (g.proper X (o.maximum g)).1
  obtain ⟨tF,cF,_⟩ := zf_check_l M Z hx F
  obtain ⟨tL,cL,_⟩ := zf_check_l M Z hx L
  obtain ⟨ts,cs,_⟩ := zf_check_l M Z hx s
  let a : Fin 4 → M.Domain := fun i => [μ,tF,tL,ts].get i
  let η : Env E 4 := ⟨fun i => [q,e.map F,e.map L,e.map s].get i, fun _ => e.map X⟩
  have vals : ∀ i, Qval_d M P U P G (a i) (η.bound i) :=
    Fin.cases value (Fin.cases (check F _ cF) (Fin.cases (check L _ cL)
      (Fin.cases (check s _ cs) (fun i => Fin.elim0 i))))
  have ok := (hasSegment_sat_l η).mpr ⟨br,sub⟩
  obtain ⟨b,gb,force⟩ := (forcing_closed_truth_l Z (o.cond Z) g hasSegment_m
    hasSegment_m_freeClosed ⟨a,fun _ => X⟩ η vals).mpr ok
  obtain ⟨d,gd,dp,db⟩ := g.directed p b gp gb
  exact ⟨d,(g.proper d gd).1,((o.order _ _).mp dp).2.2,
    b,(g.proper b gb).1,((o.order _ _).mp db).2.2,a,rfl,cF,cL,cs,force⟩

end Quotient

section DenseOpens
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate EitherDecision / eitherDecision_m (X P U μ F T S p s) in M using Z :=
  ⟪decides_sat_l(X,P,U,μ,F,T,p,s) ∨ decides_sat_l(X,P,U,μ,F,S,p,s)⟫

set_predicate AtLength / atLength_m (X P U μ Y F T S p n) in M using Z :=
  ⟪∃ s ∈ F, fn0_sat_l(n,Y,s) ∧ EitherDecision(X,P,U,μ,F,T,S,p,s)⟫

set_predicate Region / region_m (X P U μ Y F T S n D) in M using Z :=
  ⟪∀ x, x ∈ D ↔ ∃ p ∈ P, x ∈ p ∧ AtLength(X,P,U,μ,Y,F,T,S,p,n)⟫

variable (o : OpenPoset (M := M) X τ P U)
    (count : ∃ enum : Nat → M.Domain, Function.Surjective enum)
    (hw : M.IsOmega w) (space : Fseq_space_d I w Y F)
    (unif : UniformBranch Z o w R f Y F T S μ)

include hw space count unif in
theorem decision_below {p n} (hp : M.mem p P) (hn : M.mem n w) :
    ∃ d, M.mem d P ∧ M.MemberSubset d p ∧ AtLength (M := M) X P U μ Y F T S d n := by
  obtain ⟨l,hl⟩ := count
  obtain ⟨G,g,gp⟩ := internal_generic_l (o.cond Z) l hl hp
    (fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ hp))
  obtain ⟨e,_,q,check,_,value,fn,sign,_⟩ := unif G g
  let E := extension_l M Z P U P G
  let W := preserves_zf_l (o.cond Z) Z g
  let J := kp_pair_l (ZF.modelsKP W)
  have qw : E.IsSetFunctionFromTo J q (e.map w) (e.map Y) := fn0_function_l (ZF.modelsKP W) fn
  have ew := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP W) hw
  have en := (e.full w _).mpr ⟨n,hn,rfl⟩
  obtain ⟨t,ft,cut,_⟩ := ds_prefix_l J W ew qw en
  obtain ⟨k,s,_,fs,kn,st⟩ :=
    image_finite_function_pull_l Z W e.map e.inj e.full hw ew en ft
  have : k = n := e.inj kn
  subst k t
  have sub := (ds_restrict_iff_l J ft qw.1).mp cut
  have sf := (space s).mpr ⟨n,hn,fs⟩
  have hs := fn0_of_function_l (ZF.modelsKP Z) fs
  rcases sign with left | right
  · obtain ⟨d,hd,dp,dec⟩ := make_decision Z o g e check value (L := T) gp left sub
    exact ⟨d,hd,dp,s,sf,hs,.inl dec⟩
  · obtain ⟨d,hd,dp,dec⟩ := make_decision Z o g e check value (L := S) gp right sub
    exact ⟨d,hd,dp,s,sf,hs,.inr dec⟩

include o in
theorem OpenPoset.open_union (A : M.Domain → Prop) {B}
    (read : ∀ p, M.mem p B ↔ M.mem p P ∧ A p) :
    ∃ D, M.mem D τ ∧ ∀ x, M.mem x D ↔ ∃ p, M.mem p P ∧ M.mem x p ∧ A p := by
  obtain ⟨D,hD,un⟩ := o.top.2 B (fun p hp => ((o.carrier p).mp ((read p).mp hp).1).1)
  refine ⟨D,hD,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨p,hp,xp⟩ := (un x (o.top.1.2.1 D hD x hx)).mp hx
    exact ⟨p,((read p).mp hp).1,xp,((read p).mp hp).2⟩
  · rintro ⟨p,hp,xp,ap⟩
    exact (un x (o.subset hp x xp)).mpr ⟨p,(read p).mpr ⟨hp,ap⟩,xp⟩

include Z o in
theorem left_open (μ F T : M.Domain) :
    ∃ D, M.mem D τ ∧ ∀ x, M.mem x D ↔ ∃ p, M.mem p P ∧ M.mem x p ∧
      ∃ s, M.mem s F ∧ Decides (M := M) X P U μ F T p s := by
  obtainₛ B,hB := ⟪p ∈ P | ∃ s ∈ F, decides_sat_l(X,P,U,μ,F,T,p,s)⟫
  exact o.open_union _ hB

include Z o in
theorem region_exists (μ Y F T S n : M.Domain) :
    ∃ D, M.mem D τ ∧ Region (M := M) X P U μ Y F T S n D := by
  obtainₛ B,hB := ⟪p ∈ P | AtLength(X,P,U,μ,Y,F,T,S,p,n)⟫
  exact o.open_union _ hB

include hw space count unif in
/-- No appeal to countable choice in an external copy of ω. The sequence
is formed in M by the unique-value graph construction. -/
theorem residual_sequence :
    ∃ B, DenseSequence (M := M) w τ B ∧
      ∀ x, ResidualPoint (M := M) w τ B x →
      ∀ n, M.mem n w → ∃ p, M.mem p P ∧ M.mem x p ∧ AtLength (M := M) X P U μ Y F T S p n := by
  obtainₛ (point) B,hB,read := ⟪n ∈ w ↦ D ∈ τ | Region(X,P,U,μ,Y,F,T,S,n,D)⟫ using (I)
  case value =>
    intro n _
    obtain ⟨D,hD,r⟩ := region_exists Z o μ Y F T S n
    exact ⟨D,hD,r,fun E h => Z.1.eq_of_same_members D E (fun x => (r x).trans (h x).symm)⟩
  have fn := fn0_of_function_l (ZF.modelsKP Z) hB
  refine ⟨B,⟨fn,?_⟩,?_⟩
  · intro i hi D _ edge p hp x xp
    have reg := ((read i D).mp edge).2
    obtain ⟨d,hd,dp,k⟩ :=
      decision_below Z o count hw space unif ((o.carrier p).mpr ⟨hp,x,xp⟩) hi
    obtain ⟨y,yd⟩ := ((o.carrier d).mp hd).2
    exact ⟨y,dp y yd,(reg y).mpr ⟨d,hd,yd,k⟩⟩
  · intro x hx n hn
    obtain ⟨D,hD,edge⟩ := fn.2.1 n hn
    exact (((read n D).mp edge).2 x).mp (hx n hn D hD edge)

end DenseOpens

end UltimateL.Sealing

