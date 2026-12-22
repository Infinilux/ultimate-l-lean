import UltimateL_CaptureRestricted
import UltimateL_CaptureInternal

/-!
# Poveda Lemma 2.8 without the restricted Skolem graph hypothesis

Use the smallest elementary hull of the old model and the low trace.
The old model names Vδ+1, so it contains Vδ. Thus every pair of a
packed low input and a low value has a common old rank window.
-/

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
    {k : Kind} {ω κ R b B E a S X A θ W V Y J H δ : M.Domain}
    {names smaller : List M.Domain}

local notation "pairs(" C ")" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

variable {C : M.Models ZFC} {CN : N.Models ZFC}
local notation "I₀" => pairs(C)
local notation "rd(" W ")" => (fun x y => Rd_entry_d x y W)

theorem powerset_base {r : M.Domain → M.Domain → Prop}
    (K : M.Models KP) (ta : M.TransitiveSet A) (ex : Elem M r A X)
    (bx : M.mem B X) (pow : M.IsPowerSetOf B R) : M.mem R X := by
  have rb : M.mem R B := (pow _).mpr (Sub.refl _ _)
  have ba := ex.1 _ bx
  have ra := ta _ ba _ rb
  let φ : Form 2 := .conj (.mem 0 1)
    (.neg (.ex (.conj (.mem 0 2) (.ex (.conj (.mem 0 1) (.neg (.mem 0 2)))))))
  refine mem_of_definable ex ⟨1,φ,fun _ => B,fun _ => bx,ra,?_,?_⟩
  · simp only [φ,Sat,push_zero]
    exact ⟨rb,fun ⟨u,_,ub,z,_,zu,nz⟩ => nz ((pow u).mp ub z zu)⟩
  · intro u _ hu
    simp only [φ,Sat,push_zero] at hu
    apply K.1.eq_of_same_members
    intro z
    exact ⟨(pow _).mp hu.1 z,fun zr => Classical.byContradiction
      (fun nu => hu.2 ⟨R,ra,rb,z,ta _ ra _ zr,zr,nu⟩)⟩

theorem dcl_capture_lift {r' : M.Domain → M.Domain → Prop} (hw : M.IsOmega ω) (std : Omega_std_d ω)
    (above : M.mem ω δ) (reg : M.IsRegularCardinal I₀ δ)
    (rank : V_d I₀ b B) (vr : V_d I₀ δ R) (db : M.mem δ b)
    (ba : Sub M B A) (below : Sub M E R)
    (va : V_d I₀ θ A) (lim : M.IsLimitOrdinal θ)
    (rel : M.IsSetRelationOn I₀ V A) (wo : M.IsSetCodedWellOrder I₀ V A)
    (hx : XCond I₀ k ω δ rd(V) A names X)
    (tr : Trace M X B J) (good : Good I₀ k ω δ r' B E J)
    (rx : M.mem R X) (pow : M.IsPowerSetOf B R) :
    ∃ Y, XCond I₀ k ω δ rd(V) A names Y ∧ EndExt M δ (V_d I₀) Y X ∧ Ch_capture_d E Y := by
  let Z := ZFC.models_zf_l C
  obtain ⟨N, en, sn, ext, cap⟩ := good
  obtain ⟨U, tu⟩ := KP.intersection_exists_d (ZF.modelsKP Z) N R
  have seed : Trace M N R U := tu
  obtain ⟨D,Y,un,d,xh,_,hy⟩ := dcl_hull C hw std above reg.isCardinal va lim rel wo hx
    (sn.mono Z seed.left) (seed.left.trans (en.1.trans ba))
  have rb : Sub M R B := fun x h => (pow x).mpr (v_transitive_l I₀ vr _ h)
  have eq := d.trace Z vr reg.isLimitOrdinal (v_transitive_l I₀ va) (v_transitive_l I₀ rank)
    rb ba hx.1 en (fun v xv vb => ext.1 _ ((tr v).mpr ⟨xv, vb⟩))
    (successor_windows rx pow) seed un
  have db' : Sub M δ B := fun x dx =>
    ZF.v_ordinal_mem_l I₀ Z rank ((v_ordinal_l I₀ rank).transitive δ db x dx)
  refine ⟨Y, hy, ⟨xh, ?_⟩, capture_transfer (v_transitive_l I₀ vr) below seed eq cap⟩
  intro x lowx xy
  have xr : M.mem x R := by
    obtain ⟨β, _, hd, W, vw, xw⟩ := lowx
    exact v_transitive_l I₀ vr W (ZF.v_mem_l I₀ Z vw vr hd) x xw
  have xn := seed.left x ((eq x).mpr ⟨xy, xr⟩)
  exact tr.left x (ext.2 x (lowx.trace tr db') xn)

/-- The extension clause for both towers. The large cardinal, naming,
tower and rank hypotheses are explicit. No Skolem graph is an input. -/
theorem dcl_lemma_2_8
    (hw : M.IsOmega ω) (std : Omega_std_d ω) (above : M.mem ω κ)
    (reg : M.IsRegularCardinal I₀ κ) (strong : M.IsStrongLimitCardinal I₀ κ)
    (vr : V_d I₀ κ R) (pow : M.IsPowerSetOf B R)
    (vb : V_d I₀ b B) (kb : M.mem κ b)
    (pred : TowerPredense I₀ k ω R E) (below : Sub M E R)
    (wb : Sub M W B)
    (data : ∀ a, NativeBad I₀ k ω κ B W E a →
      Nonempty (SupercompactData M N C CN κ R B a))
    (rank : V_d I₀ θ A) (lim : M.IsLimitOrdinal θ)
    (rel : M.IsSetRelationOn I₀ V A) (wo : M.IsSetCodedWellOrder I₀ V A)
    (hx : XCond I₀ k ω κ rd(V) A names X)
    (seq : Fseq_space_d I₀ ω B S)
    (named : ∀ a, NativeBad I₀ k ω κ B W E a → M.mem a X) (sx : M.mem S X) (bx : M.mem B X) :
    ∃ Y, XCond I₀ k ω κ rd(V) A names Y ∧ EndExt M κ (V_d I₀) Y X ∧ Ch_capture_d E Y := by
  let Z := ZFC.models_zf_l C
  obtain ⟨a,bad⟩ := native_bad_exists I₀ Z k ω κ B W E
  obtain ⟨d⟩ := data a bad
  have ns := native_nonstationary (S := S) hw std above reg strong vr pow vb wb pred bad d
  obtain ⟨J, tj⟩ := KP.intersection_exists_d (ZF.modelsKP Z) X B
  have tj : Trace M X B J := tj
  have ba : Sub M B A := v_transitive_l I₀ rank B (hx.1.1 _ bx)
  have out := trace_outside_nonstationary C rank lim hx.1 std seq
    ⟨κ, ZF.v_ordinal_mem_l I₀ Z vb kb⟩ (fun m h => ((bad m).mp h).1) ns (named _ bad) sx bx tj
  have good : NativeGood I₀ k ω κ B W E J := by
    apply Classical.byContradiction
    intro no
    exact out ((bad J).mpr ⟨tj.right, hx.2.2.mono Z tj.left, no⟩)
  have rx := powerset_base (ZF.modelsKP Z) (v_transitive_l I₀ rank) hx.1 bx pow
  exact dcl_capture_lift (C := C) hw std above reg vb vr kb ba below rank lim rel wo hx tj
    (good.external Z hw (v_transitive_l I₀ vb)) rx pow

theorem dcl_projection_lift (hw : M.IsOmega ω) (std : Omega_std_d ω)
    (above : M.mem ω δ) (card : M.IsCardinal I₀ δ)
    (rank : V_d I₀ b B) (db : M.mem δ b) (ba : Sub M B A)
    (va : V_d I₀ θ A) (lim : M.IsLimitOrdinal θ) (lb : M.IsLimitOrdinal b)
    (rel : M.IsSetRelationOn I₀ V A) (wo : M.IsSetCodedWellOrder I₀ V A)
    (hx : XCond I₀ k ω δ rd(V) A names X)
    (hy : XCond I₀ k ω δ rd(V) B smaller Y)
    (tr : Trace M X B J) (ey : EndExt M δ (V_d I₀) Y J)
    (win : Windows M X B B) :
    ∃ H, XCond I₀ k ω δ rd(V) A names H ∧ EndExt M δ (V_d I₀) H X ∧ Trace M H B Y := by
  let Z := ZFC.models_zf_l C
  obtain ⟨U,H,un,d,xh,_,hH⟩ := dcl_hull C hw std above card va lim rel wo hx
    hy.2.2 (hy.1.1.trans ba)
  have yy : Trace M Y B Y := fun x => ⟨fun h => ⟨h, hy.1.1 x h⟩, And.left⟩
  have eq := d.trace Z rank lb (v_transitive_l _ va) (v_transitive_l _ rank) (Sub.refl _ _)
    ba hx.1 hy.1
    (fun v xv vb => ey.1 v ((tr v).mpr ⟨xv, vb⟩)) win yy un
  have δB : Sub M δ B := fun x hx' => ZF.v_ordinal_mem_l I₀ Z rank
    ((v_ordinal_l I₀ rank).transitive _ db _ hx')
  refine ⟨H, hH, ey.of_restrict tr eq xh δB ?_, eq⟩
  rintro x ⟨β, _, hd, U, vu, hx'⟩
  exact v_transitive_l I₀ rank _ (ZF.v_mem_l I₀ Z vu rank
    ((v_ordinal_l I₀ rank).transitive _ db _ hd)) x hx'

/-- The complete exact-projection property, conditional only on the listed
model, order and cofinal rank-window hypotheses. The map is total even
outside the poset; the order and lifting clauses apply on its carrier. -/
theorem dcl_lemma_2_6 (hw : M.IsOmega ω) (std : Omega_std_d ω)
    (above : M.mem ω δ) (card : M.IsCardinal I₀ δ)
    (rank : V_d I₀ b B) (db : M.mem δ b) (ba : Sub M B A)
    (namedB : B ∈ names) (named : ∀ x, x ∈ smaller → x ∈ names)
    (inside : ∀ x, x ∈ smaller → M.mem x B)
    (va : V_d I₀ θ A) (lim : M.IsLimitOrdinal θ) (lb : M.IsLimitOrdinal b)
    (rel : M.IsSetRelationOn I₀ V A) (wo : M.IsSetCodedWellOrder I₀ V A)
    (code : ∀ X, XCond I₀ k ω δ rd(V) A names X → Windows M X B B) :
    ∃ π : M.Domain → M.Domain,
      (∀ X, Trace M X B (π X)) ∧
      (∀ X, XCond I₀ k ω δ rd(V) A names X → XCond I₀ k ω δ rd(V) B smaller (π X)) ∧
      (∀ X Y, EndExt M δ (V_d I₀) Y X → EndExt M δ (V_d I₀) (π Y) (π X)) ∧
      (∀ X Y, XCond I₀ k ω δ rd(V) A names X → XCond I₀ k ω δ rd(V) B smaller Y →
        EndExt M δ (V_d I₀) Y (π X) →
        ∃ H, XCond I₀ k ω δ rd(V) A names H ∧ EndExt M δ (V_d I₀) H X ∧ π H = Y) := by
  let Z := ZFC.models_zf_l C
  obtain ⟨π, tr⟩ := Classical.axiomOfChoice
    (fun X => KP.intersection_exists_d (ZF.modelsKP Z) X B)
  refine ⟨π, tr, fun X h => h.project Z ba (h.2.1 B namedB) named inside (tr X),
    fun X Y h => h.restrict (tr X) (tr Y), ?_⟩
  intro X Y hx hy ey
  obtain ⟨H, hh, eh, th⟩ :=
    dcl_projection_lift (C := C) hw std above card rank db ba va lim lb rel wo hx hy (tr X) ey (code X hx)
  exact ⟨H, hh, eh, Trace.unique (tr H) th Z.1⟩

end UltimateL.CaptureModel
