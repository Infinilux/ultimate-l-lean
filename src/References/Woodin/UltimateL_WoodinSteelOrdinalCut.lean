import UltimateL_WoodinSteelClassification

/-! A genuine ordinal presentation of the strict Wadge degrees makes
a cut at a specified ordinal OD. Uniqueness uses separation and
internal membership-minimality, not external well-foundedness. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro UltimateL.Sealing Reduction
universe u
variable {D : Structure.{u}} (Z : D.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate RankedWadge / rankedWadge_m (w R P α f) in D using Z.1 :=
  ⟪(∀ A, A ∈ P ↔ A ⊆ R) ∧ KP.ord0_sat_l(α) ∧
    fn0_sat_l(P,α,f) ∧ (∀ i ∈ α, ∃ A ∈ P, rd_entry0_sat_l(A,i,f)) ∧
    ∀ A ∈ P, ∀ B ∈ P, ∀ i ∈ α, ∀ j ∈ α,
       rd_entry0_sat_l(A,i,f) → rd_entry0_sat_l(B,j,f) →
       (WadgeStrict(w,R,A,B) ↔ i ∈ j)⟫

set_predicate WadgeOrdinalCut / wadgeOrdinalCut_m (w R η Γ) in D using Z.1 :=
  ⟪∃ P α f, RankedWadge(w,R,P,α,f) ∧
    ∀ A, A ∈ Γ ↔ A ∈ P ∧ ∃ i ∈ η, rd_entry0_sat_l(A,i,f)⟫

include Z in
/-- Two genuine rank maps for the same strict comparison agree on
each input. Pick a least disputed rank *internally*: predecessors of
either candidate rank then witness membership in the other. -/
theorem ranked_wadge_agrees {w R P Q α β f g : D.Domain}
    (a : RankedWadge w R P α f) (b : RankedWadge w R Q β g) :
    ∀ x i j, Rd_entry_d (M:=D) x i f → Rd_entry_d (M:=D) x j g → i = j := by
  let hZF := Z
  obtain ⟨p,oa,ff,fs,ab⟩ := a
  obtain ⟨q,ob,gg,gs,ba⟩ := b
  obtain rfl := Z.1.eq_of_same_members P Q (fun x => (p x).trans (q x).symm)
  let hf := fn0_function_l K ff
  let hg := fn0_function_l K gg
  intro x u v xu xv
  apply Classical.byContradiction
  intro neq
  obtainₛ Bad,read := ⟪i ∈ α | ∃ A ∈ P, ∃ j ∈ β,
    rd_entry0_sat_l(A,i,f) ∧ rd_entry0_sat_l(A,j,g) ∧ i ≠ j⟫
  have bad := (read u).mpr ⟨hf.output_mem_of_pairMember xu,x,hf.input_mem_of_pairMember xu,
    v,hg.output_mem_of_pairMember xv,xu,xv,neq⟩
  obtain ⟨i,ib,min⟩ := KP.mem_minimal_exists_d K ⟨u,bad⟩
  obtain ⟨iα,A,aP,j,jβ,ai,aj,ij⟩ := (read i).mp ib
  have same (C k l : D.Domain) (kc : D.mem k i) (ck : Rd_entry_d (M:=D) C k f)
      (cl : Rd_entry_d (M:=D) C l g) : k = l := by
    apply Classical.byContradiction
    intro bad
    exact min k ((read k).mpr ⟨hf.output_mem_of_pairMember ck,C,hf.input_mem_of_pairMember ck,
      l,hg.output_mem_of_pairMember cl,ck,cl,bad⟩) kc
  apply ij
  apply Z.1.eq_of_same_members i j
  intro k
  constructor
  · intro ki
    obtain ⟨C,cP,ck⟩ := fs k (oa.transitive i iα k ki)
    obtain ⟨l,lβ,cl⟩ := hg.2.2 C cP
    have rk := (ab C cP A aP k (oa.transitive i iα k ki) i iα ck ai).mpr ki
    exact same C k l ki ck cl ▸ (ba C cP A aP l lβ j jβ cl aj).mp rk
  · intro kj
    obtain ⟨C,cP,ck⟩ := gs k (ob.transitive j jβ k kj)
    obtain ⟨l,lα,cl⟩ := hf.2.2 C cP
    have rk := (ba C cP A aP k (ob.transitive j jβ k kj) j jβ ck aj).mpr kj
    have li := (ab C cP A aP l lα i iα cl ai).mp rk
    exact (same C l k li cl ck).symm ▸ li

include Z in
theorem wadge_ordinal_cut_unique {w R η Γ Δ : D.Domain}
    (a : WadgeOrdinalCut w R η Γ) (b : WadgeOrdinalCut w R η Δ) : Γ = Δ := by
  obtain ⟨P,α,f,p,read⟩ := a
  obtain ⟨Q,β,g,q,read'⟩ := b
  have changeRank (x i : D.Domain) (xi : Rd_entry_d (M:=D) x i f) :
      D.mem x Q ∧ Rd_entry_d (M:=D) x i g := by
    have xP := (fn0_function_l K p.2.2.1).input_mem_of_pairMember xi
    have xQ := (q.1 x).mpr ((p.1 x).mp xP)
    obtain ⟨j,_,xj⟩ := q.2.2.1.2.1 x xQ
    exact ⟨xQ,(ranked_wadge_agrees Z p q x i j xi xj).symm ▸ xj⟩
  apply Z.1.eq_of_same_members Γ Δ
  intro x
  constructor
  · intro hx
    obtain ⟨_,i,hi,xi⟩ := (read x).mp hx
    exact (read' x).mpr ⟨(changeRank x i xi).1,i,hi,(changeRank x i xi).2⟩
  · intro hx
    obtain ⟨xQ,j,jη,xj⟩ := (read' x).mp hx
    have xP := (p.1 x).mpr ((q.1 x).mp xQ)
    obtain ⟨i,_,xi⟩ := p.2.2.1.2.1 x xP
    exact (read x).mpr ⟨xP,i,(ranked_wadge_agrees Z p q x i j xi xj).symm ▸ jη,xi⟩

/-- The rank map is existentially quantified in the defining formula:
the only ordinal cut parameter is η, not a rank graph or a real. -/
theorem od_of_wadge_ordinal_cut {w R η Γ : D.Domain}
    (real : Baire_d I w R) (ord : D.IsOrdinal η) (cut : WadgeOrdinalCut w R η Γ) :
    Od_d (M:=D) Γ := by
  have ow := real.1.isOrdinal K
  apply (ob_ordinal_parameter_l Z ow).mp
  let φ : UnarySchema 3 :=
    { code := closedₛ wadgeOrdinalCut_m (.bound 1) (.bound 2) (.bound 3) .newest }
  let ρ : Env D 3 := ⟨fun i => [w,R,η].get i,fun _ => w⟩
  apply ob_closed_l Z w φ ρ (Fin.cases (ob_ordinal_l Z w ow)
    (Fin.cases (baire_ob Z real w) (Fin.cases (ob_ordinal_l Z w ord) (fun i => i.elim0))))
  intro Y
  simp only [schema_read,φ]
  exact (wadgeOrdinalCut_sat_l Z Z K (ρ.push Y) (.bound 1) (.bound 2) (.bound 3) .newest).trans
    ⟨fun h => wadge_ordinal_cut_unique Z h cut,fun eq => eq.symm ▸ cut⟩

include Z in
/-- An actual counterexample to membership in the ordinal cut shows
its boundary degree is in the rank range. Taking a representative of
that degree needs no choice of an externally least ordinal. -/
theorem strict_boundary_set_of_wadge_ordinal_cut {w R η Γ X : D.Domain}
    (ord : D.IsOrdinal η) (cut : WadgeOrdinalCut w R η Γ)
    (xR : D.MemberSubset X R) (outside : ¬ D.mem X Γ) :
    ∃ B, D.MemberSubset B R ∧ ¬ D.mem B Γ ∧
      ∀ A, D.mem A Γ ↔ D.MemberSubset A R ∧ WadgeStrict w R A B := by
  obtain ⟨P,α,f,⟨pow,oa,ff,fs,rel⟩,read⟩ := cut
  have xP := (pow X).mpr xR
  obtain ⟨i,ii,xi⟩ := ff.2.1 X xP
  have eta : D.mem η α := by
    rcases ord.trichotomy Z.1 (oa.mem ii) (KP.difference_exists_d K)
      (KP.intersection_exists_d K η i) with eq | lt | gt
    · exact (Z.1.eq_of_same_members η i eq).symm ▸ ii
    · exact oa.transitive i ii η lt
    · exact (outside ((read X).mpr ⟨xP,i,gt,xi⟩)).elim
  obtain ⟨B,bP,bη⟩ := fs η eta
  let hf := fn0_function_l K ff
  have bOut : ¬ D.mem B Γ := by
    intro bΓ
    obtain ⟨_,j,jη,bj⟩ := (read B).mp bΓ
    have eq := hf.1.2 B j η bj bη
    exact KP.mem_irrefl_d K η (eq ▸ jη)
  refine ⟨B,(pow B).mp bP,bOut,fun A => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨aP,i,iη,ai⟩ := (read A).mp h
    have ia := hf.output_mem_of_pairMember ai
    exact ⟨(pow A).mp aP,(rel A aP B bP i ia η eta ai bη).mpr iη⟩
  · rintro ⟨aR,ab⟩
    have aP := (pow A).mpr aR
    obtain ⟨i,ia,ai⟩ := ff.2.1 A aP
    exact (read A).mpr ⟨aP,i,(rel A aP B bP i ia η eta ai bη).mp ab,ai⟩

section Relative
variable {M : Structure.{u}} (ZM : M.Models ZF)
variable {w R Γ S : M.Domain} (s : Seed (M:=M) Γ R S)
local_alias "N" => relativeModel ZM S
local_alias "W" => la_model_zf_l S ZM s.transitive
local_alias "J" => kp_pair_l (ZF.modelsKP W)
local_alias "Iₘ" => kp_pair_l (ZF.modelsKP ZM)
local_alias "r" => s.real ZM
local_alias "g" => gamma ZM s

/-- The classification part of Steel 8.5 from a certified ordinal rank
cut. Starting with any actual missing real set, choose an outsider
at the boundary. Its model is exactly the derived model and it is OD
there from a single member of the represented pointclass. What
remains is to construct the Wadge ordinal cut and the subsequent
scale/uniformization argument. -/
theorem classify_ranked_wadge_counterexample
    (real : Baire_d Iₘ w R) (good : TopGamma (M:=M) w R Γ)
    {v η X : N.Domain} (small : Baire_d J v r) (ord : N.IsOrdinal η)
    (cut : WadgeOrdinalCut v r η g) (xR : N.MemberSubset X r)
    (outside : ¬ N.mem X g) :
    ∃ (B T : M.Domain), ∃ bL : La_d S B, ∃ _t : Seed (M:=M) B R T,
      M.MemberSubset B R ∧ ¬ M.mem B Γ ∧
      (∀ x, La_d S x ↔ La_d T x) ∧
      ∃ a : N.Domain, N.mem a g ∧ Ob_d (M:=N) a ⟨B,bL⟩ := by
  obtain ⟨b,bR,bOut,br⟩ := strict_boundary_set_of_wadge_ordinal_cut W ord cut xR outside
  have inner := la_inner_l ZM s.transitive
  let i : FullMap N M := ⟨Subtype.val,inner.inj,inner.full⟩
  have omega : i.map v = w := KP.kp_omega_image_eq_l (ZF.modelsKP W) (ZF.modelsKP ZM)
    i.map i.inj i.full small.1 real.1
  have big : Baire_d Iₘ (i.map v) (i.map r) := omega.symm ▸ real
  have rd (a d : N.Domain) : Reduces (M:=N) v r a d ↔ Reduces (M:=M) w R a.val d.val := by
    rw [← omega]
    exact reduces_iff_same_reals ZM W i small big
  have boundary : IsStrictBoundary w R Γ S b.val := by
    intro A
    constructor
    · intro aΓ
      obtain ⟨a,ag,rfl⟩ := (i.full g A).mp aΓ
      obtain ⟨aR,lt,nlt⟩ := (br a).mp ag
      exact ⟨(image_subset_iff_l i.map i.inj i.full).mpr aR,a.property,(rd a b).mp lt,
        fun h => nlt ((rd b a).mpr h)⟩
    · rintro ⟨sub,aL,lt,nlt⟩
      let a : N.Domain := ⟨A,aL⟩
      exact i.mem.mpr ((br a).mpr ⟨(image_subset_iff_l i.map i.inj i.full).mp sub,
        (rd a b).mpr lt,fun h => nlt ((rd b a).mp h)⟩)
  obtain ⟨T,t⟩ := seed_exists ZM b.val R
  have od := od_of_wadge_ordinal_cut W small ord cut
  exact ⟨b.val,T,b.property,t,(image_subset_iff_l i.map i.inj i.full).mpr bR,
    fun h => bOut (i.mem.mp h),same_relative_model_of_strict_boundary ZM s t real b.property boundary,
    outsider_od_from_one_gamma_parameter ZM s real good od b.property⟩
end Relative

#print axioms ranked_wadge_agrees
#print axioms wadge_ordinal_cut_unique
#print axioms od_of_wadge_ordinal_cut
#print axioms strict_boundary_set_of_wadge_ordinal_cut
#print axioms classify_ranked_wadge_counterexample
end UltimateL.Intro.WeakCollapse

