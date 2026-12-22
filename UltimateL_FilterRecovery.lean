import UltimateL_UnionElementary
import UltimateL_NativeCover
/-!
# Recovering the side generic from its union (Claim 2.17.3)

We include the containment clause Y ⊆ ⋃K, as well as agreement below
the cutoff. This is the end-extension order of Definition 2.4. No
equivalence with the shorter displayed formula on p. 13 is required.
The converse uses a genuine small hull and an internally dense set.
-/

namespace UltimateL.FilterRecovery
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CoveringInternal UltimateL.CaptureModel
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
    (C : M.Models ZFC) {k : Kind} {ω δ A P R D T G X Y J : M.Domain}
    {r : M.Domain → M.Domain → Prop} {names : List M.Domain}
    {K : M.Domain → Prop}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

theorem compatible_mem (zf : M.Models ZF) (gen : Generic_d M P R P K)
    (refl : ∀ p, M.mem p P → Entry_d M p p R)
    (yp : M.mem Y P) (compat : ∀ X, K X → Cmp_d M P R P X Y) : K Y := by
  obtainₛ E, read := ⟪q ∈ P | entry_sat_l(q, Y, R) ∨ ¬ Cmp_d(P, R, P, q, Y)⟫
  obtain ⟨p, hp⟩ := gen.inhabited
  have dense : Dense_d M P R P (fun q => M.mem q E) p := by
    intro q hq
    by_cases h : Cmp_d M P R P q Y
    · obtain ⟨r, hr, ry⟩ := h
      exact ⟨r, hr, (read r).mpr ⟨hr.1, Or.inl ry⟩⟩
    exact ⟨q, ⟨hq.1, hq.2.1, refl q hq.1⟩, (read q).mpr ⟨hq.1, Or.inr h⟩⟩
  obtain ⟨q, hq, qe⟩ := gen.meets p hp E dense
  exact gen.upward q Y hq yp (((read q).mp qe).2.resolve_right (fun h => h (compat q hq)))

variable (order : ∀ X Y, Entry_d M X Y R ↔
      M.mem X P ∧ M.mem Y P ∧ EndExt M δ (V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))) X Y)
    (gen : Generic_d M P R P K)

include C order gen

theorem finite_in_one {m : Nat} (b : Fin m → M.Domain)
    (hb : ∀ i, unionK M K (b i)) :
    ∃ L, K L ∧ ∀ i, M.mem (b i) L := by
  induction m with
  | zero =>
    obtain ⟨p, hp⟩ := gen.inhabited
    exact ⟨p, hp, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨X, hx, b0⟩ := hb 0
    obtain ⟨Y, hy, rest⟩ := ih (fun i => b i.succ) (fun i => hb i.succ)
    obtain ⟨L, hl, lx, ly⟩ := gen.directed X Y hx hy
    exact ⟨L, hl, Fin.cases (((order L X).mp lx).2.2.1 _ b0)
      (fun i => ((order L Y).mp ly).2.2.1 _ (rest i))⟩

/-- The key finiteness argument: each point of Hull(X ∪ Y) comes from
a finite range over Y, hence occurs in a single stronger member of K.
The hypothesis on the graph is closure under the chosen Skolem operations;
a mere witness-picking property without definability is not adequate. -/
theorem seed_in_union (hw : M.IsOmega ω) (std : Omega_std_d ω)
    (sk : SkolemGraph I ω A D T G r)
    (closed : ∀ L, M.mem L P → Fc_closed_d I ω T G L)
    (xk : K X) (yu : ∀ y, M.mem y Y → unionK M K y)
    (hull : Fc_seed_d I ω A T G X Y J) :
    ∀ z, M.mem z J → unionK M K z := by
  intro z hz
  obtain ⟨L, ⟨n, s, F, hn, fs, ran, l⟩, zl⟩ :=
    (ZF.fc_seed_finite_l I Z hw sk.fn hull z).mp hz
  obtain ⟨m, num⟩ := std n hn
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice (fun i : Fin m => num_exists_l (ZF.modelsKP Z) i.val)
  have hc (i : Fin m) : M.mem (a i) n := (num_members_l (ZF.modelsKP Z).1 num).mpr ⟨i, ha i⟩
  obtain ⟨b, hb⟩ := Classical.axiomOfChoice (fun i => fs.2.2 _ (hc i))
  obtain ⟨W, wk, bw⟩ := finite_in_one C order gen b (fun i => yu _ (hb i).1)
  obtain ⟨B, bk, bx, bw'⟩ := gen.directed X W xk wk
  have fb : M.MemberSubset F B := by
    intro t ht
    obtain ⟨x, edge⟩ := (ran t).mp ht
    obtain ⟨i, hi⟩ := (num_members_l (ZF.modelsKP Z).1 num).mp (fs.input_mem_of_pairMember edge)
    obtain rfl := num_unique_l (ZF.modelsKP Z).1 hi (ha i)
    rw [fs.1.2 _ t (b i) edge (hb i).2]
    exact ((order B W).mp bw').2.2.1 _ (bw i)
  exact ⟨B, bk, l.2.2.2.2 B ((order B X).mp bx).2.2.1 fb
    (closed B (gen.proper B bk).1) z zl⟩

theorem generic_trace (xk : K X) :
    (∀ z, M.mem z X → unionK M K z) ∧
    (∀ z, Low M δ (V_d I) X z → unionK M K z → M.mem z X) := by
  refine ⟨fun z hz => ⟨X, xk, hz⟩, ?_⟩
  rintro z low ⟨Y, yk, yz⟩
  obtain ⟨B, _, bx, by'⟩ := gen.directed X Y xk yk
  exact ((order B X).mp bx).2.2.2 z low (((order B Y).mp by').2.2.1 z yz)

theorem recover (hw : M.IsOmega ω) (std : Omega_std_d ω)
    (above : M.mem ω δ) (card : M.IsCardinal I δ)
    (carrier : ∀ L, M.mem L P ↔ XCond I k ω δ r A names L)
    (sk : SkolemGraph I ω A D T G r)
    (closed : ∀ L, M.mem L P → Fc_closed_d I ω T G L) (Y : M.Domain) :
    K Y ↔ M.mem Y P ∧ (∀ z, M.mem z Y → unionK M K z) ∧
      (∀ z, Low M δ (V_d I) Y z → unionK M K z → M.mem z Y) := by
  constructor
  · exact fun h => ⟨(gen.proper Y h).1, generic_trace C order gen h⟩
  rintro ⟨yp, yu, low⟩
  apply compatible_mem Z gen
    (fun p hp => (order p p).mpr ⟨hp, hp, EndExt.refl _ _ _ _⟩) yp
  intro X xk
  have xp := (gen.proper X xk).1
  have hy := (carrier Y).mp yp
  obtain ⟨L, hull, hl⟩ := sk.seed C hw above card ((carrier X).mp xp) hy.2.2 hy.1.1
  have lu := seed_in_union C order gen hw std sk closed xk yu hull
  have lp := (carrier L).mpr hl
  have lx := (order L X).mpr ⟨lp, xp, hull.1,
    fun z h hz => (generic_trace C order gen xk).2 z h (lu z hz)⟩
  have ly := (order L Y).mpr ⟨lp, yp, hull.2.1, fun z h hz => low z h (lu z hz)⟩
  exact ⟨L, ⟨lp, fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ lp), lx⟩, ly⟩

/-- Equivalent bounded formula. This avoids computing a rank in a
different extension: it only tests membership and the *old* order graph. -/
theorem bounded (hw : M.IsOmega ω) (std : Omega_std_d ω)
    (above : M.mem ω δ) (card : M.IsCardinal I δ)
    (carrier : ∀ L, M.mem L P ↔ XCond I k ω δ r A names L)
    (sk : SkolemGraph I ω A D T G r)
    (closed : ∀ L, M.mem L P → Fc_closed_d I ω T G L) (Y : M.Domain) :
    K Y ↔ M.mem Y P ∧ (∀ z, M.mem z Y → unionK M K z) ∧
      ∀ z, unionK M K z → ∃ L, M.mem L P ∧ Entry_d M L Y R ∧ M.mem z L := by
  constructor
  · intro yk
    refine ⟨(gen.proper _ yk).1, (generic_trace C order gen yk).1, ?_⟩
    rintro z ⟨X, xk, zx⟩
    obtain ⟨L, lk, lx, ly⟩ := gen.directed X Y xk yk
    exact ⟨L, (gen.proper _ lk).1, ly, ((order L X).mp lx).2.2.1 _ zx⟩
  · rintro ⟨yp, yu, covers⟩
    refine (recover C order gen hw std above card carrier sk closed Y).mpr ⟨yp, yu, ?_⟩
    intro z low zu
    obtain ⟨L, _, ly, zl⟩ := covers z zu
    exact ((order L Y).mp ly).2.2.2 _ low zl

end UltimateL.FilterRecovery
