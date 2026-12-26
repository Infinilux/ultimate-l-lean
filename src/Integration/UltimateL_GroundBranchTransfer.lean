import UltimateL_MatchRealFragments
import UltimateL_SteelBranch
import YesMetaZFC.Model.Forcing.Ground.SmallMeasureRepresentatives

/-! # Comparing descents of grounded homogeneous systems in the two extensions

Only the coherent system already supplied by ground-coded measures is
compared here. No production theorem for universally Baire sets, and no
existence of a real-matching collapse, is asserted.
-/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality
universe u v

section Measures
variable {M N : Structure.{u}} (k : FullMap M N) {X U : M.Domain} {ν : N.Domain}

/-- A lifted ultrafilter whose positive basis consists of checked old
measure-one sets. Its ground trace is therefore fixed, not chosen anew. -/
def GroundGenerated (X U : M.Domain) (ν : N.Domain) : Prop :=
  FilterZF.Maximal_d (ℳ := N) (k.map X) ν ∧
  ∀ A, N.mem A ν ↔ N.MemberSubset A (k.map X) ∧
    ∃ B, M.mem B U ∧ N.MemberSubset (k.map B) A

theorem GroundGenerated.oldTrace (h : GroundGenerated k X U ν)
    (u : FilterZF.Maximal_d (ℳ := M) X U) : OldTrace k X U ν := by
  intro B
  constructor
  · intro hb
    have sub := u.1.1 B hb
    exact ⟨sub,(h.2 _).mpr ⟨mapped_sub k sub,B,hb,fun _ a => a⟩⟩
  · rintro ⟨sub,hb⟩
    obtain ⟨_,C,hc,inc⟩ := (h.2 _).mp hb
    exact u.1.2.2.1 C B hc (fun x hx => k.mem.mp (inc _ (k.mem.mpr hx))) sub

theorem projects_of_generated {p U' : M.Domain} {ν' : N.Domain}
    (u : FilterZF.Maximal_d (ℳ := M) X U') (h : GroundGenerated k X U ν)
    (h' : GroundGenerated k X U' ν') (proj : Projects (M:=M) U U' p) :
    Projects (M:=N) ν ν' (k.map p) := by
  intro A ha
  obtain ⟨_,B,hb,sub⟩ := (h.2 A).mp ha
  obtain ⟨L,hL,read⟩ := proj B hb
  refine ⟨k.map L,((h'.oldTrace k u) _).mp hL |>.2,?_⟩
  intro x hx
  obtain ⟨d,hd,rfl⟩ := (k.full L x).mp hx
  obtain ⟨y,hy,dy⟩ := read d hd
  exact ⟨k.map y,sub _ (k.mem.mpr hy),mapped_edge k dy⟩

theorem drop_of_trace {p f g : M.Domain} (trace : OldTrace k X U ν)
    (h : Drops (M:=M) U p f g) : Drops (M:=N) ν (k.map p) (k.map f) (k.map g) := by
  obtain ⟨A,ha,law⟩ := h
  refine ⟨k.map A,((trace A).mp ha).2,?_⟩
  intro x hx
  obtain ⟨b,hb,rfl⟩ := (k.full A x).mp hx
  obtain ⟨y,r,s,by',yr,bs,sr⟩ := law b hb
  exact ⟨k.map y,k.map r,k.map s,mapped_edge k by',mapped_edge k yr,mapped_edge k bs,k.mem.mpr sr⟩
end Measures



section GeneratedRows
variable {N : Structure.{u}}

set_predicate GeneratedBasis / generatedBasis_m (X U V) in N :=
  ⟪∀ Y, Y ∈ V ↔ Y ⊆ X ∧ ∃ B ∈ U, B ⊆ Y⟫

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {P U w X Pool κ sizeBound : M.Domain} {G : M.Domain → Prop}
    (ord : Cond_order_d M P U P) (gen : Generic_d M P U P G)
local_alias "A" => extension_l M Z P U P G
local_alias "ZA" => preserves_zf_l ord Z gen
local_alias "IA" => kp_pair_l (ZF.modelsKP ZA)
variable (a : FullMap M A) (ground : ∀ x, Gval_d M P U P G x (a.map x))
local_alias "idx" => {n : M.Domain // M.mem n w}
local_alias "ra" => (fun n : idx => a.map n.val)

include ord gen ground in
/-- A single checked-valued row of old ultrafilters has an actual internal
row of canonical lifts. Completeness is preserved, and the whole row is
formed by internal Choice with a fixed double-powerset bound. -/
theorem lift_checked_ground_row {i : M.Domain}
    (size : M.IsSetInjectionFromTo I i P sizeBound) (small : M.mem sizeBound κ)
    {μ : idx → M.Domain} {F : A.Domain}
    (code : Fn0_d (a.map w) (a.map Pool) F)
    (read : ∀ n, Rd_entry_d (ra n) (a.map (μ n)) F)
    (origin : ∀ n, FilterZF.Maximal_d (ℳ := M) X (μ n) ∧ Ed_complete_d κ X (μ n)) :
    ∃ ν, Coded (M:=A) (a.map w) ra ν ∧
      ∀ n, GroundGenerated a X (μ n) (ν n) ∧ Ed_complete_d (a.map κ) (a.map X) (ν n) := by
  have zA : A.Models ZF := ZA
  obtain ⟨d,gd⟩ := gen.inhabited
  obtain ⟨a',checks,_,_⟩ := check_map_l ord Z gen gd
  have eq : a' = a.map :=
    funext fun x => (gval_check_map_l ord Z gen gd a' checks _ _).mp (ground x)
  subst a'
  have get (n : idx) : ∃ V, GroundGenerated a X (μ n) V ∧ Ed_complete_d (a.map κ) (a.map X) V := by
    obtain ⟨V,u,complete,basis,_⟩ := sm_complete_l C ord gen gd a.inj a.full checks
      small size (origin n).1 (origin n).2
    exact ⟨V,⟨u,basis⟩,complete⟩
  have basis_iff (n : idx) (V : A.Domain) : GeneratedBasis (a.map X) (a.map (μ n)) V ↔
      (∀ Y, A.mem Y V ↔ A.MemberSubset Y (a.map X) ∧
        ∃ B, M.mem B (μ n) ∧ A.MemberSubset (a.map B) Y) := by
    exact ⟨fun l Y => (l Y).trans (and_congr_right fun _ =>
      ⟨fun ⟨B,hB,sub⟩ => by
        obtain ⟨C,hC,rfl⟩ := (a.full (μ n) B).mp hB
        exact ⟨C,hC,sub⟩,
        fun ⟨B,hB,sub⟩ => ⟨a.map B,a.mem.mpr hB,sub⟩⟩),
      fun l Y => (l Y).trans (and_congr_right fun _ =>
        ⟨fun ⟨B,hB,sub⟩ => ⟨a.map B,a.mem.mpr hB,sub⟩,fun ⟨B,hB,sub⟩ => by
          obtain ⟨C,hC,rfl⟩ := (a.full (μ n) B).mp hB
          exact ⟨C,hC,sub⟩⟩)⟩
  let ρ : Env A 2 := ⟨fun i => [a.map X,F].get i,fun _ => a.map X⟩
  let φ : BinarySchema 2 := {code := closedₛ .existsE (.conj
      (rd_entry0_m (.bound 2) .newest (.bound 4))
      (generatedBasis_m (.bound 3) .newest (.bound 1)))}
  have law n Y : φ.denote ρ (ra n) Y ↔ GeneratedBasis (a.map X) (a.map (μ n)) Y := by
    have aux : φ.denote ρ (ra n) Y ↔ ∃ B, Rd_entry_d (ra n) B F ∧ GeneratedBasis (a.map X) B Y := by
      simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
        rd_entry0_sat_l ZA.1,generatedBasis_sat_l]
      rfl
    exact aux.trans ⟨fun ⟨B,hB,l⟩ => unique_edge code hB (read n) ▸ l,
      fun l => ⟨a.map (μ n),read n,l⟩⟩
  obtain ⟨D,dp⟩ := ZF.exists_powerSet ZA (a.map X)
  obtain ⟨S,sp⟩ := ZF.exists_powerSet ZA D
  have cover : Covers (M:=A) (a.map w) ra := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := (a.full w x).mp hx
    exact ⟨⟨n,hn⟩,rfl⟩
  obtain ⟨ν,names,picks⟩ := choose_rows (preserves_zfc_l ord C gen) φ ρ cover
    (fun n => a.mem.mpr n.property) (S:=S) (by
      intro n
      obtain ⟨V,u,_⟩ := get n
      exact ⟨V,(sp V).mpr (fun B hB => (dp B).mpr (u.1.1.1 B hB)),
        (law n V).mpr ((basis_iff n V).mpr u.2)⟩)
  refine ⟨ν,names,fun n => ?_⟩
  obtain ⟨V,v,d⟩ := get n
  have nb := (basis_iff n (ν n)).mp ((law n (ν n)).mp (picks n).2)
  have same := ZA.1.eq_of_same_members V (ν n) fun B => (v.2 B).trans (nb B).symm
  exact same ▸ ⟨v,d⟩

end GeneratedRows

section Move
variable {M B : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {P U w X κ sizeBound : M.Domain} {G : M.Domain → Prop}
    (ord : Cond_order_d M P U P) (gen : Generic_d M P U P G)
local_alias "A" => extension_l M Z P U P G
local_alias "ZA" => preserves_zf_l ord Z gen
variable (a : FullMap M A) (ground : ∀ x, Gval_d M P U P G x (a.map x))
    (ZB : B.Models ZF) (b : FullMap M B)
    {D : Structure.{v}} (ZD : D.Models ZF) (e : FullMap A D) (f : FullMap B D)
    (align : ∀ x, e.map (a.map x) = f.map (b.map x))
    (rows : ∀ (S : M.Domain) (q : A.Domain), Fn0_d (a.map w) (a.map S) q →
      ∃ t, Fn0_d (b.map w) (b.map S) t ∧ e.map q = f.map t)
local_alias "idx" => {n : M.Domain // M.mem n w}
local_alias "ra" => (fun n : idx => a.map n.val)
local_alias "rb" => (fun n : idx => b.map n.val)

variable {μ : idx → M.Domain} {νA : idx → A.Domain} {νB : idx → B.Domain}
    {next : idx → idx → Prop} {p : M.Domain}
    (origin : ∀ n, FilterZF.Maximal_d (ℳ := M) X (μ n) ∧ Ed_complete_d κ X (μ n))
    (liftA : ∀ n, GroundGenerated a X (μ n) (νA n))
    (liftB : ∀ n, GroundGenerated b X (μ n) (νB n))
    (proj : ∀ n m, next n m → Projects (M:=M) (μ n) (μ m) p)
    (pfn : Fn0_d (M:=M) X X p)

include ord gen ground ZB ZD align rows origin liftA liftB proj pfn in
/-- Normalize every function in a descending row modulo its lifted measure,
choose the entire row inside the source extension, then move the checked
approximants and recover each strict drop in the recipient. -/
theorem move_grounded_descent {i : M.Domain}
    (small : M.IsSetInjectionFromTo I i P sizeBound) (smallκ : M.mem sizeBound κ)
    (measures : Coded (M:=A) (a.map w) ra νA)
    (d : Descent (M:=A) (a.map w) (a.map X) ra νA next (fun _ _ => a.map p)) :
    Descent (M:=B) (b.map w) (b.map X) rb νB next (fun _ _ => b.map p) := by
  obtain ⟨Y',g,oY',coded,typed,drops⟩ := d
  obtain ⟨Y,oY,rfl⟩ := every_ordinal_old Z ord gen a ground oY'
  obtain ⟨S,pool⟩ := ZF.exists_functionSpace Z I X Y
  have cover : Covers (M:=A) (a.map w) ra := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := (a.full w x).mp hx
    exact ⟨⟨n,hn⟩,rfl⟩
  obtain ⟨d,gd⟩ := gen.inhabited
  obtain ⟨a',checks,_,_⟩ := check_map_l ord Z gen gd
  have eq : a' = a.map :=
    funext fun x => (gval_check_map_l ord Z gen gd a' checks _ _).mp (ground x)
  subst a'
  obtain ⟨r,cr,agrees⟩ := choose_agreement (preserves_zfc_l ord C gen)
    cover measures coded (S := a.map S) (by
      intro n
      have ft := fn0_function_l (ZF.modelsKP ZA) (typed n)
      obtain ⟨h,H,fh,hH,law⟩ := sm_normalize_l C ord gen gd a.inj a.full checks
        smallκ small (origin n).1 (origin n).2 ft
      have old := fn0_of_function_l (ZF.modelsKP Z) fh
      have sub := (origin n).1.1.1 H hH
      have hlarge := ((GroundGenerated.oldTrace a (liftA n) (origin n).1) H).mp hH |>.2
      exact ⟨a.map h,a.mem.mpr ((pool h).mpr fh),agree_old a old sub hlarge (fun x hx y xy => law x y hx xy)⟩)
  obtain ⟨F,fnA,readA⟩ := retarget_code cover cr (fun n => (agrees n).1)
  obtain ⟨T,fnB,eqT⟩ := rows S F fnA
  have ht (n : idx) : ∃ h, Fn0_d (M:=M) X Y h ∧ a.map h = r n ∧
      Rd_entry_d (M:=B) (b.map n.val) (b.map h) T := by
    obtain ⟨h,hS,ha⟩ := (a.full S (r n)).mp ((agrees n).1)
    have ee := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP ZA)) ZD.1
    have fe := image_entry_iff_l f.map f.inj f.full (KP.exists_pair (ZF.modelsKP ZB)) ZD.1
    have ev := (ee (a.map n.val) (a.map h) F).mp (ha.symm ▸ readA n)
    rw [align n.val,align h,eqT] at ev
    exact ⟨h,fn0_of_function_l (ZF.modelsKP Z) ((pool h).mp hS),ha,(fe _ _ _).mpr ev⟩
  let h (n : idx) := Classical.choose (ht n)
  have hf (n : idx) := (Classical.choose_spec (ht n)).1
  have ha (n : idx) := (Classical.choose_spec (ht n)).2.1
  have readB (n : idx) := (Classical.choose_spec (ht n)).2.2
  have liftFn {N : Structure.{u}} (ZN : N.Models ZF) (k : FullMap M N)
      {V W F : M.Domain} (fn : Fn0_d (M:=M) V W F) :
      Fn0_d (M:=N) (k.map V) (k.map W) (k.map F) :=
    (fe_fn_image_l Z.1 ZN.1 k.map k.inj k.full _ _ _).mp fn
  have oB := (KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP ZB) b.map b.inj b.full).mp oY
  refine ⟨b.map Y,fun n => b.map (h n),oB,⟨b.map S,T,fnB,readB⟩,
    fun n => liftFn ZB b (hf n),?_⟩
  intro n m nm
  have comp := projects_of_generated a (origin m).1 (liftA n) (liftA m) (proj n m nm)
  have dropA := replace_drop (liftA m).1 comp (liftFn ZA a pfn)
    (typed n) (typed m) ((ha n).symm ▸ (agrees n).2) ((ha m).symm ▸ (agrees m).2) (drops n m nm)
  have dropM := trace_drop Z a ((liftA m).oldTrace a (origin m).1) (liftA m).1 pfn (hf n) (hf m) dropA
  exact drop_of_trace b ((liftB m).oldTrace b (origin m).1) dropM

end Move


section Compare
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {P U P' U' w X κ sizeBound : M.Domain} {G G' : M.Domain → Prop}
    (ord : Cond_order_d M P U P) (gen : Generic_d M P U P G)
    (ord' : Cond_order_d M P' U' P') (gen' : Generic_d M P' U' P' G')
local_alias "A" => extension_l M Z P U P G
local_alias "B" => extension_l M Z P' U' P' G'
local_alias "ZA" => preserves_zf_l ord Z gen
local_alias "ZB" => preserves_zf_l ord' Z gen'
variable (a : FullMap M A) (b : FullMap M B)
    (groundA : ∀ x, Gval_d M P U P G x (a.map x))
    (groundB : ∀ x, Gval_d M P' U' P' G' x (b.map x))
    {D : Structure.{v}} (ZD : D.Models ZF) (e : FullMap A D) (f : FullMap B D)
    (align : ∀ x, e.map (a.map x) = f.map (b.map x))
    (rows : ∀ (S : M.Domain) (q : D.Domain),
      (∃ t, Fn0_d (a.map w) (a.map S) t ∧ e.map t = q) ↔
      (∃ t, Fn0_d (b.map w) (b.map S) t ∧ f.map t = q))
local_alias "idx" => {n : M.Domain // M.mem n w}
local_alias "ra" => (fun n : idx => a.map n.val)
local_alias "rb" => (fun n : idx => b.map n.val)

include ord gen ord' gen' groundA groundB ZD align rows in
/-- The bad-branch test agrees on the identified real for one coherent
ground-generated system. The size bound is below the completeness of its
ground measures. Covers and all chosen rows use internal ω. -/
theorem grounded_badBranch_iff
    {i j Q L p : M.Domain} {GA SA : A.Domain} {GB SB : B.Domain}
    {x : A.Domain} {y : B.Domain} (realEq : e.map x = f.map y)
    {μ : idx → M.Domain} {νA : idx → A.Domain} {νB : idx → B.Domain}
    (size : M.IsSetInjectionFromTo I i P sizeBound)
    (size' : M.IsSetInjectionFromTo I j P' sizeBound)
    (small : M.mem sizeBound κ)
    (lab : Fn0_d (M:=M) w L Q) (pfn : Fn0_d (M:=M) X X p)
    (gA : Fn0_d (M:=A) (a.map w) SA GA)
    (gB : Fn0_d (M:=B) (b.map w) SB GB)
    (readA : ∀ n, Rd_entry_d (ra n) (νA n) GA)
    (readB : ∀ n, Rd_entry_d (rb n) (νB n) GB)
    (origin : ∀ n, FilterZF.Maximal_d (ℳ := M) X (μ n) ∧ Ed_complete_d κ X (μ n))
    (liftA : ∀ n, GroundGenerated a X (μ n) (νA n))
    (liftB : ∀ n, GroundGenerated b X (μ n) (νB n))
    (project : ∀ n m, Step (a.map Q) x (ra n) (ra m) → Projects (M:=M) (μ n) (μ m) p) :
    BadBranch (a.map w) (a.map X) (a.map Q) (a.map p) GA x ↔
      BadBranch (b.map w) (b.map X) (b.map Q) (b.map p) GB y := by
  have coverA : Covers (M:=A) (a.map w) ra := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := (a.full w z).mp hz
    exact ⟨⟨n,hn⟩,rfl⟩
  have coverB : Covers (M:=B) (b.map w) rb := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := (b.full w z).mp hz
    exact ⟨⟨n,hn⟩,rfl⟩
  have labA := (fe_fn_image_l Z.1 ZA.1 a.map a.inj a.full _ _ _).mp lab
  have labB := (fe_fn_image_l Z.1 ZB.1 b.map b.inj b.full _ _ _).mp lab
  have step (n m : idx) : Step (a.map Q) x (ra n) (ra m) ↔ Step (b.map Q) y (rb n) (rb m) := by
    have left := map_step e (n := ra n) (m := ra m) (x := x) labA
    have right := map_step f (n := rb n) (m := rb m) (x := y) labB
    rw [realEq,align Q,align n.val,align m.val] at left
    exact left.trans right.symm
  have rowAB (S : M.Domain) (q : A.Domain) (fn : Fn0_d (a.map w) (a.map S) q) : ∃ t, Fn0_d (b.map w) (b.map S) t ∧ e.map q = f.map t := by
    obtain ⟨t,ft,eq⟩ := (rows S (e.map q)).mp ⟨q,fn,rfl⟩
    exact ⟨t,ft,eq.symm⟩
  have rowBA (S : M.Domain) (q : B.Domain) (fn : Fn0_d (b.map w) (b.map S) q) : ∃ t, Fn0_d (a.map w) (a.map S) t ∧ f.map q = e.map t := by
    obtain ⟨t,ft,eq⟩ := (rows S (f.map q)).mpr ⟨q,fn,rfl⟩
    exact ⟨t,ft,eq.symm⟩
  constructor
  · intro bad
    have d := (branch_iff coverA gA readA).mp bad
    have moved := move_grounded_descent C ord gen a groundA ZB b ZD e f align rowAB
      origin liftA liftB project pfn size small ⟨SA,GA,gA,readA⟩ d
    obtain ⟨Y,g,oY,code,typed,drop⟩ := moved
    exact (branch_iff coverB gB readB).mpr
      ⟨Y,g,oY,code,typed,fun n m nm => drop n m ((step n m).mpr nm)⟩
  · intro bad
    have d := (branch_iff coverB gB readB).mp bad
    obtain ⟨Y,g,oY,code,typed,drop⟩ := d
    have d' : Descent (M:=B) (b.map w) (b.map X) rb νB
        (fun n m => Step (a.map Q) x (ra n) (ra m)) (fun _ _ => b.map p) :=
      ⟨Y,g,oY,code,typed,fun n m nm => drop n m ((step n m).mp nm)⟩
    exact (branch_iff coverA gA readA).mpr <|
      move_grounded_descent C ord' gen' b groundB ZA a ZD f e (fun z => (align z).symm) rowBA
        origin liftB liftA project pfn size' small ⟨SB,GB,gB,readB⟩ d'


include ord gen ord' gen' groundA groundB ZD align rows in
/-- Build the target's canonical lifted row from the actual source row and
the shared checked-valued sequences, and compare the tests on each common
real. Only the source needs to supply a coherent ground-generated system. -/
theorem transport_grounded_branch_test
    {i j Q L p : M.Domain} {GA SA : A.Domain}
    {μ : idx → M.Domain} {νA : idx → A.Domain}
    (size : M.IsSetInjectionFromTo I i P sizeBound)
    (size' : M.IsSetInjectionFromTo I j P' sizeBound)
    (small : M.mem sizeBound κ)
    (lab : Fn0_d (M:=M) w L Q) (pfn : Fn0_d (M:=M) X X p)
    (gA : Fn0_d (M:=A) (a.map w) SA GA)
    (readA : ∀ n, Rd_entry_d (ra n) (νA n) GA)
    (origin : ∀ n, FilterZF.Maximal_d (ℳ := M) X (μ n) ∧ Ed_complete_d κ X (μ n))
    (liftA : ∀ n, GroundGenerated a X (μ n) (νA n)) :
    ∃ (SB GB : B.Domain) (νB : idx → B.Domain),
      Fn0_d (b.map w) SB GB ∧ (∀ n, Rd_entry_d (rb n) (νB n) GB) ∧
      (∀ n, GroundGenerated b X (μ n) (νB n) ∧ Ed_complete_d (b.map κ) (b.map X) (νB n)) ∧
      ∀ (x : A.Domain) (y : B.Domain), e.map x = f.map y →
        (∀ n m, Step (a.map Q) x (ra n) (ra m) → Projects (νA n) (νA m) (a.map p)) →
        (BadBranch (a.map w) (a.map X) (a.map Q) (a.map p) GA x ↔
          BadBranch (b.map w) (b.map X) (b.map Q) (b.map p) GB y) := by
  have coverA : Covers (M:=A) (a.map w) ra := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := (a.full w z).mp hz
    exact ⟨⟨n,hn⟩,rfl⟩
  have traceA n := (liftA n).oldTrace a (origin n).1
  obtain ⟨⟨Pool,bound⟩,raw⟩ := trace_list Z ZA a coverA ⟨SA,GA,gA,readA⟩ traceA
  obtain ⟨F,fA,rowA⟩ := retarget_code coverA raw (fun n => a.mem.mpr (bound n))
  obtain ⟨H,fB,eq⟩ := (rows Pool (e.map F)).mp ⟨F,fA,rfl⟩
  have rowB (n : idx) : Rd_entry_d (rb n) (b.map (μ n)) H := by
    have ee := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP ZA)) ZD.1
    have fe := image_entry_iff_l f.map f.inj f.full (KP.exists_pair (ZF.modelsKP ZB)) ZD.1
    have line := (ee (ra n) (a.map (μ n)) F).mp (rowA n)
    rw [align n.val,align (μ n),←eq] at line
    exact (fe _ _ _).mpr line
  obtain ⟨νB,⟨SB,GB,gB,readB⟩,liftB⟩ := lift_checked_ground_row C ord' gen' b groundB size' small
    fB rowB origin
  refine ⟨SB,GB,νB,gB,readB,liftB,fun x y realEq proj => ?_⟩
  have groundProjection n m nm :=
    trace_projects Z a (traceA n) (traceA m) (liftA m).1 pfn (proj n m nm)
  exact grounded_badBranch_iff C ord gen ord' gen' a b groundA groundB ZD e f align rows realEq
    size size' small lab pfn gA gB readA readB origin liftA (fun n => (liftB n).1) groundProjection

end Compare

#print axioms lift_checked_ground_row
#print axioms transport_grounded_branch_test
#print axioms move_grounded_descent
#print axioms grounded_badBranch_iff

end UltimateL.Sealing.Measure
