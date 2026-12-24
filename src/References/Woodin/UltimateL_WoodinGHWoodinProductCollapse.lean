import UltimateL_WoodinGHWoodinProductStage

/-! # Coherent native collapses for transitive rank-bounded HOD products

Restriction to a transitive stage need not literally contain all predecessor
*functions*: they can take arbitrary values off a large set. Instead trim each
such function, preserve its local-HOD property and its class, then prove that
the genuine internal Mostowski recursions agree. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {I U F X Y A R B S : M.Domain}

include Z in
private theorem cast_raw (u : IsFilter_d (ℳ:=M) I U) (f g t : Section I F)
    (h : RawEq U f.graph g.graph) :
    (RawMem U f.graph t.graph ↔ RawMem U g.graph t.graph) ∧
    (RawMem U t.graph f.graph ↔ RawMem U t.graph g.graph) := by
  have e := (raw_eq Z u f g).mp h
  have lt (a b : Section I F) := raw_mem Z u a b
  constructor
  · rw [lt f t,lt g t]
    exact ⟨fun h => large_mono (large_and u e h) (fun _ q => q.1 ▸ q.2),
      fun h => large_mono (large_and u e h) (fun _ q => q.1.symm ▸ q.2)⟩
  · rw [lt t f,lt t g]
    exact ⟨fun h => large_mono (large_and u e h) (fun _ q => q.1 ▸ q.2),
      fun h => large_mono (large_and u e h) (fun _ q => q.1.symm ▸ q.2)⟩

include Z in
theorem value_congr (u : IsFilter_d (ℳ:=M) I U) (s : Stage I U F X A R)
    {f g x y : M.Domain} (fa : M.mem f A) (ga : M.mem g A) (eq : RawEq U f g)
    (v : Wc_value_d A R f x) (w : Wc_value_d A R g y) : x=y := by
  apply Z.1.eq_of_same_members
  intro z
  rw [wc_value_equation_l Z.1 (ZF.separates_l Z) s.wf v,wc_value_equation_l Z.1 (ZF.separates_l Z) s.wf w]
  refine exists_congr fun t => and_congr_right fun ta => and_congr ?_ Iff.rfl
  apply (s.edges t f).trans
  rw [s.edges]
  exact ⟨fun h => ⟨ta,ga,(cast_raw Z u (repSection s fa) (repSection s ga) (repSection s ta) eq).2.mp h.2.2⟩,
    fun h => ⟨ta,fa,(cast_raw Z u (repSection s fa) (repSection s ga) (repSection s ta) eq).2.mpr h.2.2⟩⟩

include Z in
theorem extends_functions {I X Y f : M.Domain} (sub : M.MemberSubset X Y) (ff : Fn0_d I X f) : Fn0_d I Y f := by
  exact ⟨fun z h => by
    obtain ⟨i,ii,x,xx,pr⟩ := ff.1 z h
    exact ⟨i,ii,x,sub x xx,pr⟩,fun i hi => by
    obtain ⟨x,xx,ix⟩ := ff.2.1 i hi
    exact ⟨x,sub x xx,ix⟩,
    fun i _ x _ y _ ix iy => (fn0_function_l K ff).1.2 i x y ix iy⟩

include Z in
theorem stage_sub (s : Stage I U F X A R) (t : Stage I U F Y B S) (xy : M.MemberSubset X Y) :
    M.MemberSubset A B := by
  intro f fa
  obtain ⟨ff,h⟩ := (s.family f).mp fa
  exact (t.family f).mpr ⟨extends_functions Z xy ff,h⟩

include Z in
/-- Collapsing at a larger bound yields the very same value. The inner
stage is transitive; the larger bound need not even be transitive. -/
theorem value_coherent (u : IsFilter_d (ℳ:=M) I U) (s : Stage I U F X A R) (t : Stage I U F Y B S)
    (xt : M.TransitiveSet X) {z₀ : M.Domain} (empty : ∀ x, ¬M.mem x z₀) (zx : M.mem z₀ X)
    (xy : M.MemberSubset X Y) {f x y : M.Domain} (fa : M.mem f A)
    (vx : Wc_value_d A R f x) (vy : Wc_value_d B S f y) : x=y := by
  have ab := stage_sub Z s t xy
  obtain ⟨C,H,h⟩ := wc_map_exists_l Z t.wf
  obtainₛ L,cut := ⟪H ↾ A⟫ using J
  have lf := cut.isSetFunctionFromTo (fn0_function_l K h.function) ab
  have close : Wc_graph_d A R L := by
    refine ⟨lf.1.1,fun a v av => ?_⟩
    obtain ⟨aa,ah⟩ := (cut.2 a v).mp av
    refine ⟨aa,fun b ba _ => (lf.2.2 b ba).imp fun y yy => yy.2,fun w => ?_⟩
    constructor
    · intro wv
      obtain ⟨b,bb,ba,bw⟩ := ((h.graph_l.2 a v ah).2.2 w).mp wv
      let old := repSection s aa
      let new := repSection t bb
      have mem : (model Z u F).mem (germ u new) (germ u old) :=
        (raw_mem Z u new old).mp ((t.edges b a).mp ba).2.2
      obtain ⟨g,ga,eq,gr⟩ := stage_full Z u s xt empty zx aa new mem
      obtain ⟨w',_,gw⟩ := h.function.2.1 g (ab g ga)
      have same := value_congr Z u t bb (ab g ga) eq ⟨H,h.graph_l,bw⟩ ⟨H,h.graph_l,gw⟩
      exact ⟨g,ga,gr,(cut.2 _ _).mpr ⟨ga,same.symm ▸ gw⟩⟩
    · rintro ⟨b,ba,below,bw⟩
      apply ((h.graph_l.2 a v ah).2.2 w).mpr
      exact ⟨b,ab b ba,(t.edges b a).mpr ⟨ab b ba,ab a aa,((s.edges b a).mp below).2.2⟩,
        ((cut.2 b w).mp bw).2⟩
  obtain ⟨y',_,fy⟩ := h.function.2.1 f (ab f fa)
  have y'y := wc_value_unique_l Z.1 (ZF.separates_l Z) t.wf (show Wc_value_d B S f y' from ⟨H,h.graph_l,fy⟩) vy
  exact (wc_value_unique_l Z.1 (ZF.separates_l Z) s.wf vx ⟨L,close,(cut.2 f y').mpr ⟨fa,fy⟩⟩).trans y'y

include Z in
private theorem stage_separates {P : M.Domain} (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U)
    (s : Stage I U F X A R) (xt : M.TransitiveSet X) {z : M.Domain} (empty : ∀ x, ¬M.mem x z) (zx : M.mem z X)
    {f g : M.Domain} (fa : M.mem f A) (ga : M.mem g A)
    (same : ∀ t, M.mem t A → (Rd_entry_d t f R ↔ Rd_entry_d t g R)) : RawEq U f g := by
  let a := repSection s fa
  let b := repSection s ga
  have lift {f g : M.Domain} (fa : M.mem f A) (ga : M.mem g A) (same : ∀ t, M.mem t A → Rd_entry_d t f R → Rd_entry_d t g R)
      (c : Section I F) (cf : (model Z u.1 F).mem (germ u.1 c) (germ u.1 (repSection s fa))) :
      (model Z u.1 F).mem (germ u.1 c) (germ u.1 (repSection s ga)) := by
    obtain ⟨d,da,e,dr⟩ := stage_full Z u.1 s xt empty zx fa c cf
    let t := repSection s da
    exact (raw_mem Z u.1 c (repSection s ga)).mp
      ((cast_raw Z u.1 c t (repSection s ga) e).1.mpr ((s.edges d g).mp (same d da dr)).2.2)
  have eq := (extensional Z params u).eq_of_same_members (germ u.1 a) (germ u.1 b) (fun q =>
    Quotient.inductionOn q (fun c => ⟨lift fa ga (fun t h => (same t h).mp) c,lift ga fa (fun t h => (same t h).mpr) c⟩))
  exact (raw_eq Z u.1 a b).mpr (Quotient.exact eq)

set_predicate FaithfulAt / faithfulAt_m (U A R a) in M :=
  ⟪∀ b ∈ A, ∀ x, Wc_value_d(A,R,a,x) → Wc_value_d(A,R,b,x) → RawEq(U,a,b)⟫

include Z in
/-- Different global product classes have distinct native collapse values.
Proof by *internal* well-founded induction on the actual stage relation. -/
theorem value_reflects {P : M.Domain} (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U)
    (s : Stage I U F X A R) (xt : M.TransitiveSet X) {z : M.Domain} (empty : ∀ x, ¬M.mem x z) (zx : M.mem z X)
    {f g x : M.Domain} (fa : M.mem f A) (ga : M.mem g A)
    (ff : Wc_value_d A R f x) (gg : Wc_value_d A R g x) : RawEq U f g := by
  let φ : UnarySchema 3 := ⟨closedₛ faithfulAt_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let η : Env M 3 := ⟨fun i => [U,A,R].get i,fun _ => A⟩
  have law a : φ.denote η a ↔ FaithfulAt U A R a := by
    simp only [φ,schema_eval,faithfulAt_sat_l Z.1]; rfl
  apply (law f).mp (wf_rel_ind_sep_l (ZF.separates_l Z) s.wf φ η ?_ f fa) g ga x ff gg
  intro a aa ih
  apply (law a).mpr
  intro b ba v va vb
  apply stage_separates Z params u s xt empty zx aa ba
  intro c ca
  constructor
  · intro edge
    obtain ⟨t,ct⟩ := wc_value_exists_l K (ZF.separates_l Z) s.wf ca
    obtain ⟨d,da,db,dt⟩ := (wc_value_equation_l Z.1 (ZF.separates_l Z) s.wf vb t).mp
      ((wc_value_equation_l Z.1 (ZF.separates_l Z) s.wf va t).mpr ⟨c,ca,edge,ct⟩)
    have e := (law c).mp (ih c ca edge) d da t ct dt
    exact (s.edges _ _).mpr ⟨ca,ba,(cast_raw Z u.1 (repSection s ca) (repSection s da) (repSection s ba) e).1.mpr
      ((s.edges d b).mp db).2.2⟩
  · intro edge
    obtain ⟨t,ct⟩ := wc_value_exists_l K (ZF.separates_l Z) s.wf ca
    obtain ⟨d,da,dA,dt⟩ := (wc_value_equation_l Z.1 (ZF.separates_l Z) s.wf va t).mp
      ((wc_value_equation_l Z.1 (ZF.separates_l Z) s.wf vb t).mpr ⟨c,ca,edge,ct⟩)
    have e := (law d).mp (ih d da dA) c ca t dt ct
    exact (s.edges _ _).mpr ⟨ca,aa,(cast_raw Z u.1 (repSection s da) (repSection s ca) (repSection s aa) e).1.mp
      ((s.edges d a).mp dA).2.2⟩

#print axioms value_coherent
#print axioms value_reflects
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
