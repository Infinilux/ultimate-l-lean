import UltimateL_CaptureAllModels

/-!
# Source nonstationarity without a standard-ω hypothesis

The avoiding graph and its specification can be chosen in X by a
single ordinary formula. Internal induction then puts every internally
finite sequence in its trace back in X.
-/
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



variable {θ F : M.Domain}


variable {a S L : M.Domain}

set_predicate AvoidGraph / avoidGraphCode (ω a S B F) in M :=
  ⟪∀ t ∈ a, ∃ q ∈ S, (∀ i ∈ ω, ∀ y ∈ B, rd_entry0_sat_l(i,y,q) → y ∈ t) ∧
     (∃ z ∈ B, rd_entry0_sat_l(q,z,F)) ∧ (∀ y ∈ t, ¬ rd_entry0_sat_l(q,y,F))⟫

theoremₛ avoidGraphCode_delta_l (ω a S B F : Term n) : (avoidGraphCode ω a S B F).IsDelta0 :=
  .forallMem _ (.existsMem _ (.conj (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.mem ..)))) (.conj (.existsMem _ (rd_entry0_delta_l ..))
      (.forallMem _ (.neg (rd_entry0_delta_l ..))))))

section
variable (tr : M.TransitiveSet A) (ne : Nonempty {x // M.mem x A}) (ext : Extensional M)
include tr ext

theorem relative_avoid (w a' s b f : (rt_model_l A ne).Domain) :
    AvoidGraph w a' s b f ↔ AvoidGraph w.val a'.val s.val b.val f.val := by
  transferₛ via tr

end

section
variable (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I₀" => kp_pair_l (ZF.modelsKP Z)
variable (hw : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP Z)) θ A)
    (lim : M.IsLimitOrdinal θ) (e : Elem M r A X)
include Z hw rank lim e

theorem trace_outside_internal
    (seq : Fseq_space_d I₀ ω B S) (ne : ∃ b, M.mem b B)
    (sub : ∀ t, M.mem t a → Sub M t B)
    (ns : ¬Fs_stationary_d I₀ ω B S a)
    (ox : M.mem ω X) (ax : M.mem a X) (sx : M.mem S X) (bx : M.mem B X)
    (tj : Trace M X B L) : ¬ M.mem L a := by
  have tr := v_transitive_l I₀ rank
  obtain ⟨F,ff,avoid⟩ := nonstationary_graph Z seq ne sub ns
  have fa := graph_in_rank Z rank lim (e.1 _ sx) (e.1 _ bx) ff
  have avoids : AvoidGraph ω a S B F := by
    intro t ht
    obtain ⟨q,qs,hy,hits,no⟩ :=
      avoids_of_not_closed (A := A) seq ff (sub t ht) (avoid t ht)
    exact ⟨q,qs,fun i iw y yb => hy i (tr _ (e.1 _ ox) _ iw) y (tr _ (e.1 _ bx) _ yb),
      hits,no⟩
  let na : Nonempty {x // M.mem x A} := ⟨⟨ω,e.1 _ ox⟩⟩
  let P := rt_model_l A na
  let w : P.Domain := ⟨ω,e.1 _ ox⟩
  let h : P.Domain := ⟨a,e.1 _ ax⟩
  let b : P.Domain := ⟨B,e.1 _ bx⟩
  let s : P.Domain := ⟨S,e.1 _ sx⟩
  let ρ : Env P 4 := ⟨push w (push h (push s (fun _ => b))),fun _ => w⟩
  have named : ∀ i, M.mem (ρ.bound i).val X :=
    Fin.cases ox (Fin.cases ax (Fin.cases sx (fun _ => bx)))
  let φ : Formula 1 5 := .conj
    (Formula.isFunctionFromTo kpair_convention_l .newest (.bound 3) (.bound 4))
    (avoidGraphCode (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest)
  have closed : φ.FreeClosed := by constructor <;> simp -implicitDefEqProofs
  have read (t : P.Domain) : Formula.satisfies (ρ.push t) φ ↔
      M.IsSetFunctionFromTo I₀ t.val S B ∧ AvoidGraph ω a S B t.val := by
    exact and_congr (rt_function_from_formula_l tr na Z.1 (KP.exists_pair K)
      (ρ.push t) .newest (.bound 3) (.bound 4))
      ((avoidGraphCode_sat_l (rt_model_ext_l Z.1 tr na) (ρ.push t) (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest).trans
        (relative_avoid tr na Z.1 w h s b t))
  obtain ⟨g,gx,hg⟩ := e.witness (rt_presents na) φ closed ρ named
    ⟨⟨F,fa⟩,(read ⟨F,fa⟩).mpr ⟨ff,avoids⟩⟩
  obtain ⟨fg,spec⟩ := (read g).mp hg
  intro la
  obtain ⟨q,qs,hy,⟨y,_,qy⟩,no⟩ := spec _ la
  obtain ⟨n,nw,fn⟩ := (seq _).mp qs
  have fl : M.IsSetFunctionFromTo I₀ q n L := by
    refine ⟨fn.1,fn.2.1,?_⟩
    intro i hin
    obtain ⟨z,zb,iz⟩ := fn.2.2 _ hin
    exact ⟨z,hy i (hw.transitive K _ nw _ hin) z zb iz,iz⟩
  exact no y (closed_trace_internal Z hw rank e gx fg tj n q y nw fl qy) qy

end

section
variable {C : M.Models ZFC}
local notation "I₀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
open UltimateL.CoveringInternal
local notation "Z₀" => ZFC.models_zf_l C

/-- Small extension at the lower rank, without any standardness assumption. -/
theorem small_extension {a : Parameters M}
    (sc : Intro.SupercompactAt I₀ a.delta) (data : a.Data I₀)
    {E X : M.Domain} (pred : TowerPredense I₀ a.kind a.omega a.towerRank E)
    (hx : a.HighCond I₀ X) (ex : M.mem E X) :
    ∃ B b J Y, V_d I₀ b B ∧ M.mem a.delta b ∧ M.IsPowerSetOf B a.towerRank ∧ Sub M B a.high ∧
      M.mem a.omega X ∧ M.mem a.towerRank X ∧ Trace M X B J ∧
      LocalClosure B Y ∧ Small I₀ a.kind a.omega a.delta Y ∧
      EndExt M a.delta (V_d I₀) Y J ∧ Ch_capture_d E Y := by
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
  have ns := supercompact_nonstationary_internal (S := S) (C := C) sc va p.limit ba hw data.above data.regular
    (inaccessible C sc).2.1 vr pow vb rb pred nat
  obtain ⟨D,bad⟩ := local_bad_exists I₀ Z₀ a.kind a.omega a.delta B F E
  have dn := local_nonstationary Z₀ hw vr (v_transitive_l I₀ vb) rb levels bad nat ns
  have named := local_bad_named Z₀ va p.limit hx.1 ox dx bx fx ex bad
  obtain ⟨J,tr⟩ := KP.intersection_exists_d (ZF.modelsKP Z₀) X B
  have tj : Trace M X B J := tr
  have out := trace_outside_internal Z₀ hw va p.limit hx.1 seq
    ⟨a.delta,ZF.v_ordinal_mem_l I₀ Z₀ vb db⟩ (fun t h => ((bad t).mp h).1) dn ox named sx bx tj
  have good : LocalGood I₀ a.kind a.omega a.delta B F E J := by
    apply Classical.byContradiction
    intro no
    exact out ((bad J).mpr ⟨tj.right,hx.2.2.mono Z₀ tj.left,no⟩)
  obtain ⟨U,cu,su,tu,cap⟩ := good
  exact ⟨B,b,J,U,vb,db,pow,ta _ ba,ox,rx,tj,cu,su,(localEnd_iff Z₀ vr rb levels).mp tu,cap⟩
end
end UltimateL.CaptureModel
