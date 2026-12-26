import ColumnZhuCapturedFilter

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}}
set_option maxHeartbeats 3000000

set_predicate ZhuLocalDense / zhu_local_dense_m (Q S D p) in M satisfies zhu_local_dense_read :=
  ⟪∀ q ∈ Q, rd_entry0_sat_l(q,p,S) → ∃ r ∈ Q, rd_entry0_sat_l(r,q,S) ∧ r ∈ D⟫

theorem zhu_local_dense_delta {n} (Q S D p : Term n) :
    (zhu_local_dense_m Q S D p).IsDelta0 :=
  .forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))))

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Finite bounded satisfaction in the actual captured membership hull
agrees with ambient truth, through its actual hereditary elementary
superstructure. This is a finite formula read, not a full ZFC assertion
for the hull. -/
theorem zhu_hull_delta_read {w H c R X d T : M.Domain}
    (hw : M.IsOmega w) (hH : M.TransitiveSet H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (hn : Nonempty {x : M.Domain // M.mem x X}) {n}
    (φ : Formula 1 n) (cl : φ.FreeClosed) (db : φ.IsDelta0)
    (ρ : Env (rt_model_l X hn) n) :
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l Subtype.val ρ) φ := by
  let L := smdl_structure_l I (R := R) model.1.2.1
  let N := smdl_structure_l I (R := T) sub.target.2.1
  let σ : Env L n := ⟨fun i=>⟨(ρ.bound i).val,sub.subset _ (ρ.bound i).property⟩,
    fun i=>⟨(ρ.free i).val,sub.subset _ (ρ.free i).property⟩⟩
  let τ : Env N n := ⟨ρ.bound,ρ.free⟩
  have eq := selem_source_l I Z hw sub elem φ cl σ τ (fun _=>rfl)
  exact (smem_formula_l I (smem_sub_l I model sub) hn φ ρ).trans
    (eq.symm.trans (smem_delta_image_l I model hH db σ))

/-- The actual hit predicate is genuinely generic over the uncollapsed
capture hull's OWN stage forcing. Ground dense tests are not silently
substituted; the fixed bounded density formula is reflected exactly. -/
theorem zhu_captured_hull_generic
    {w χ H c R X d T δ V Q S : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (count : M.CardinalLessOrEqual I X w)
    (wX : M.mem w X) (vX : M.mem V X) (qX : M.mem Q X) (sX : M.mem S X)
    (lim : M.IsLimitOrdinal δ) (rank : V_d I δ V) (wV : M.mem w V)
    (carrier : Ct_carrier_d I w V Q)
    (order : ∀ a b, Entry_d M a b S ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d a b)
    (capture : ∀ D,M.mem D X→M.MemberSubset D V→Ct_predense_d I w V D→Ch_capture_d D X) :
    let hn : Nonempty {x : M.Domain // M.mem x X} := ⟨⟨Q,qX⟩⟩
    let N := rt_model_l X hn
    Generic_d N ⟨Q,qX⟩ ⟨S,sX⟩ ⟨Q,qX⟩ (fun p => ZhuCapturedCondition X Q p.val) := by
  let hn : Nonempty {x : M.Domain // M.mem x X} := ⟨⟨Q,qX⟩⟩
  let N := rt_model_l X hn
  let Q₀ : N.Domain := ⟨Q,qX⟩
  let S₀ : N.Domain := ⟨S,sX⟩
  let tr := ZF.h_transitive_l I Z hH
  have ext := (selem_sigma1_sub_l I Z hw model sub elem).extensional_l Z.1 tr
  have eN : Extensional N := ⟨fun a b h => Subtype.ext (ext a.val a.property b.val b.property
    (fun x hx=>h ⟨x,hx⟩))⟩
  have entry (a b : N.Domain) : Entry_d N a b S₀ ↔ Entry_d M a.val b.val S := by
    let ρ : Env N 3 := ⟨fun i=>[a,b,S₀].get i,fun _=>a⟩
    let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
    have cl : φ.FreeClosed := by decide
    exact ((rd_entry0_sat_l eN ρ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).symm.trans
      ((zhu_hull_delta_read CM hw tr model sub elem hn φ cl (rd_entry0_delta_l ..) ρ).trans
      (rd_entry0_sat_l Z.1 (image_env_l Subtype.val ρ) (.bound (0:Fin 3)) (.bound 1) (.bound 2))))
  obtain ⟨inh,up,dir,meets⟩ := zhu_captured_filter CM hw reg above hH model sub elem count
    wX vX qX sX lim rank wV carrier order capture
  change Generic_d N Q₀ S₀ Q₀ (fun p=>ZhuCapturedCondition X Q p.val)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp
    refine ⟨hp.1,fun eq=>?_⟩
    have eq' : p.val = Q := congrArg Subtype.val eq
    exact KP.mem_irrefl_d (ZF.modelsKP Z) Q (eq' ▸ hp.1)
  · obtain ⟨p,hp⟩ := inh
    exact ⟨⟨p,hp.2.1⟩,hp⟩
  · intro p q hp hq pq
    exact up p.val q.val hp hq q.property ((order p.val q.val).mp ((entry p q).mp pq)).2.2
  · intro p q hp hq
    obtain ⟨r,hr,rp,rq⟩ := dir p.val q.val hp hq
    let r' : N.Domain := ⟨r,hr.2.1⟩
    exact ⟨r',hr,(entry r' p).mpr ((order r p.val).mpr ⟨hr.1,hp.1,rp⟩),
      (entry r' q).mpr ((order r q.val).mpr ⟨hr.1,hq.1,rq⟩)⟩
  · intro p hp D dense
    let ρ : Env N 4 := ⟨fun i=>[Q₀,S₀,D,p].get i,fun _=>p⟩
    let φ : Formula 1 4 := zhu_local_dense_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    have cl : φ.FreeClosed := by decide
    have sat : Formula.satisfies ρ φ := by
      apply (zhu_local_dense_read eN ρ ..).mpr
      intro q hq hqp
      have nq : q ≠ Q₀ := by
        intro eq
        have eq' : q.val = Q := congrArg Subtype.val eq
        have hq' : M.mem q.val Q := hq
        exact KP.mem_irrefl_d (ZF.modelsKP Z) Q (eq' ▸ hq')
      obtain ⟨r,hr,rd⟩ := dense q ⟨hq,nq,hqp⟩
      exact ⟨r,hr.1,hr.2.2,rd⟩
    have den := (zhu_local_dense_read Z.1 (image_env_l Subtype.val ρ) ..).mp
      ((zhu_hull_delta_read CM hw tr model sub elem hn φ cl (zhu_local_dense_delta ..) ρ).mp sat)
    change ZhuLocalDense Q S D.val p.val at den
    have dens : Dense_d M Q S Q (fun q=>M.mem q D.val) p.val := by
      intro q hq
      obtain ⟨r,rQ,rq,rd⟩ := den q hq.1 hq.2.2
      exact ⟨r,⟨rQ,fun eq=>KP.mem_irrefl_d (ZF.modelsKP Z) Q (eq ▸ rQ),rq⟩,rd⟩
    obtain ⟨q,hq,qd⟩ := meets p.val hp D.val D.property dens
    exact ⟨⟨q,hq.2.1⟩,hq,qd⟩

#print axioms zhu_hull_delta_read
#print axioms zhu_captured_hull_generic
end UltimateL.RouteCol
