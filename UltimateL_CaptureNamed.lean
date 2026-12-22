import UltimateL_CaptureBad
import UltimateL_NamedHierarchy
import UltimateL_StableCapture
import UltimateL_PrelimCardinal

namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {n m k : Nat} {A X Y U x y z ω κ W R G B T D : M.Domain}

open UltimateL.CoveringInternal
universe v
variable {N : Structure.{v}} {C : M.Models ZFC} {CN : N.Models ZFC}
    {k : Kind} {δ b θ E F V : M.Domain} {names : List M.Domain} {a : Parameters M}
local notation "rd(" W ")" => (fun x y => Rd_entry_d x y W)
local notation "Z₀" => ZFC.models_zf_l C
local notation "I₀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

/-- The particular large-cardinal transport used in 2.8. This deliberately
records the required embedding data. In particular it is **not** silently
identified with the internally quantified supercompactness formula. -/
def EmbeddingSupply (C' : M.Models ZFC) (a : Parameters M) : Prop :=
  ∀ B, M.IsPowerSetOf B a.towerRank →
    ∀ E H, NativeBad (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C'))) a.kind a.omega a.delta B a.towerRank E H →
      ∃ N : Structure.{v}, ∃ CN : N.Models ZFC,
        Nonempty (SupercompactData M N C' CN a.delta a.towerRank B H)

/-- The named forcing capture extension. The hierarchy, lower rank,
space of finite tuples and avoiding family are all derived, not given.
Only the external embedding supply and ω-standardness remain in addition
to the supercompactness and named forcing data. -/
theorem named_lemma_2_8 (std : Omega_std_d a.omega)
    (sc : Intro.SupercompactAt I₀ a.delta) (data : a.Data I₀)
    (supply : EmbeddingSupply.{u,v} C a) : CaptureLift a I₀ := by
  intro E pred below X hx ex
  have hw := data.towerData.omega
  have vr := data.towerData.rank
  have dx : M.mem a.delta X := hx.2.1 _ (by simp [Parameters.highNames])
  obtain ⟨V,_,_,p⟩ := (Parameters.Data.posets C data).2
  have va := data.highRank
  have ta := v_transitive_l I₀ va
  have ox := omega_named Z₀ va hw (ta _ (hx.1.1 _ dx) _ data.above) hx.1
  obtain ⟨rx,F,fx,_,levels⟩ := high_named_hierarchy C data hx
  obtain ⟨b,ob,suc⟩ := KP.ordinal_successor_l (ZF.modelsKP Z₀) (v_ordinal_l I₀ vr)
  obtain ⟨B,vb⟩ := ZF.v_exists_l I₀ Z₀ ob
  have db : M.mem a.delta b := (suc _).mpr (Or.inr (fun _ => Iff.rfl))
  have pow := ZF.v_successor_l I₀ Z₀ vr vb suc
  have rb : Sub M a.towerRank B := fun t h => (pow t).mpr (v_transitive_l I₀ vr _ h)
  have ba := v_power_mem_l I₀ va p.limit (hx.1.1 _ rx) pow
  have bx := power_mem (ZF.modelsKP Z₀) ta hx.1 rx ba pow
  obtain ⟨S,seq⟩ := ZF.fseq_space_exists_l I₀ Z₀ hw B
  have sx := sequences_named Z₀ va p.limit hw (hx.1.1 _ ox) hx.1 bx seq
  obtain ⟨H,nat⟩ := native_bad_exists I₀ Z₀ a.kind a.omega a.delta B a.towerRank E
  obtain ⟨L,cl,⟨d⟩⟩ := supply B pow E H nat
  have ns := native_nonstationary (S := S) hw std data.above data.regular
    (inaccessible C sc).2.1 vr pow vb rb pred nat d
  obtain ⟨D,bad⟩ := local_bad_exists I₀ Z₀ a.kind a.omega a.delta B F E
  have dn := local_nonstationary Z₀ hw vr (v_transitive_l I₀ vb) rb levels bad nat ns
  have named := local_bad_named Z₀ va p.limit hx.1 ox dx bx fx ex bad
  obtain ⟨J,tr⟩ := KP.intersection_exists_d (ZF.modelsKP Z₀) X B
  have tj : Trace M X B J := tr
  have out := trace_outside_nonstationary C va p.limit hx.1 std seq
    ⟨a.delta,ZF.v_ordinal_mem_l I₀ Z₀ vb db⟩ (fun t h => ((bad t).mp h).1) dn named sx bx tj
  have good : LocalGood I₀ a.kind a.omega a.delta B F E J := by
    apply Classical.byContradiction
    intro no
    exact out ((bad J).mpr ⟨tj.right,hx.2.2.mono Z₀ tj.left,no⟩)
  obtain ⟨U,cu,su,tu,cap⟩ := good
  obtain ⟨Y,hy,ext,caught⟩ := local_capture_lift (C := C) (names := a.highNames)
    hw std data.above data.regular vb vr db (ta _ ba) below va p.limit p.coded p.well
    ⟨hx.1.agree p.agrees,hx.2⟩ tj ⟨U,cu,su,(localEnd_iff Z₀ vr rb levels).mp tu,cap⟩ ox rx pow
  exact ⟨Y,⟨hy.1.agree (fun x hx y hy => (p.agrees x hx y hy).symm),hy.2⟩,ext,caught⟩

end UltimateL.CaptureModel
