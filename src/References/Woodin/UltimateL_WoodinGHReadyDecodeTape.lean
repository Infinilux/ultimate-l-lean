import UltimateL_WoodinGHReadyTapeSupport

/-! Exact ambient reading of a fixed true pair (q,x) of the original decoder.
The witness for the relative cumulative hierarchy and the assignment space
are retained, not recomputed in the universe. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {T U S κ : M.Domain}


def GhFixedHit (T q x : M.Domain) : Prop :=
  ∃ qt : M.mem q T, ∃ xt : M.mem x T,
    let Y := rt_model_l T ⟨⟨x,xt⟩⟩
    let v : Y.Domain := ⟨q,qt⟩
    let r : Y.Domain := ⟨x,xt⟩
    Formula.satisfies (⟨Fin.cases r (fun _ => v),fun _ => v⟩ : Env Y 2) decode

def GhLocalTape (T w X e a s x : M.Domain) : Prop :=
  ∃ E, GhRelativeAssignments Z T w X E ∧ GhFixedLocal Z T w X e a s x E ∧
    ∀ y, M.mem y T → GhFixedLocal Z T w X e a s y E → y = x

def GhRootTape (T w q x : M.Domain) : Prop :=
  ∃ α z p t X e a s, M.mem w T ∧ M.mem x T ∧ M.mem X T ∧ M.mem e T ∧ M.mem a T ∧ M.mem s T ∧
    GhPairCert J T α z t ∧ GhPairCert J T t p q ∧ Vr_d T α X ∧
    (∀ i, ¬ M.mem i e) ∧ M.mem e X ∧ GhSyntaxTape Z T w a z ∧ GhSeqTape Z T w s p ∧
    GhLocalTape Z T w X e a s x

include Z in
set_option maxHeartbeats 2500000 in
theorem gh_root_tape_read {w q x : M.Domain} (tr : M.TransitiveSet T) (rud : Rd_closed_d T)
    (ow : M.IsOmega w) (wt : M.mem w T) :
    GhFixedHit (M:=M) T q x ↔ GhRootTape Z T w q x := by
  constructor
  · rintro ⟨qt,xt,yes⟩
    let n : Nonempty {y // M.mem y T} := ⟨⟨x,xt⟩⟩
    let Y := rt_model_l T n
    let v : Y.Domain := ⟨w,wt⟩
    let Q : Y.Domain := ⟨q,qt⟩
    let r : Y.Domain := ⟨x,xt⟩
    have ov := rt_omega_l tr n Z.1 v ow
    obtain ⟨α,z,p,t,pair,pair',u,X,e,a,s,ou,rank,he,ex,sc,os,loc⟩ :=
      (gh_native_decode_read Z tr n rud Q r).mp yes
    have eq := ou.eq_l (rt_model_ext_l Z.1 tr n) ov
    subst u
    exact ⟨α.val,z.val,p.val,t.val,X.val,e.val,a.val,s.val,wt,xt,X.property,e.property,a.property,s.property,
      (gh_pair_cert_read Z tr n rud α z t).mp pair,(gh_pair_cert_read Z tr n rud t p Q).mp pair',
      gh_native_v_to_rank Z tr n rud α X rank,fun i ie => he ⟨i,tr e.val e.property i ie⟩ ie,ex,
      (gh_syntax_tape_read Z tr n rud v a z).mp sc,(gh_seq_tape_read Z tr n rud v s p).mp os,
      (gh_od_local_read Z tr n rud v X e a s r).mp loc⟩
  rintro ⟨α,z,p,t,X,e,a,s,_,xt,Xt,et,at',st,pair,pair',rank,he,ex,sc,os,loc⟩
  let n : Nonempty {y // M.mem y T} := ⟨⟨x,xt⟩⟩
  let Y := rt_model_l T n
  let v : Y.Domain := ⟨w,wt⟩
  let Q : Y.Domain := ⟨q,pair'.2.2.1⟩
  let r : Y.Domain := ⟨x,xt⟩
  let α' : Y.Domain := ⟨α,pair.1⟩
  let z' : Y.Domain := ⟨z,pair.2.1⟩
  let t' : Y.Domain := ⟨t,pair'.1⟩
  let p' : Y.Domain := ⟨p,pair'.2.1⟩
  let X' : Y.Domain := ⟨X,Xt⟩
  let e' : Y.Domain := ⟨e,et⟩
  let a' : Y.Domain := ⟨a,at'⟩
  let s' : Y.Domain := ⟨s,st⟩
  exact ⟨Q.property,xt,(gh_native_decode_read Z tr n rud Q r).mpr
    ⟨α',z',p',t',(gh_pair_cert_read Z tr n rud α' z' t').mpr pair,
      (gh_pair_cert_read Z tr n rud t' p' Q).mpr pair',v,X',e',a',s',rt_omega_l tr n Z.1 v ow,
      gh_rank_to_native_v Z tr n rud α' X' rank,fun i => he i.val,ex,
      (gh_syntax_tape_read Z tr n rud v a' z').mpr sc,(gh_seq_tape_read Z tr n rud v s' p').mpr os,
      (gh_od_local_read Z tr n rud v X' e' a' s' r).mpr loc⟩⟩

include Z in
theorem gh_fixed_hit_exists {w x : M.Domain} (tr : M.TransitiveSet T) (rud : Rd_closed_d T)
    (ow : M.IsOmega w) (wt : M.mem w T) :
    GhNativeRootDecoder (M:=M) T x decode ↔ ∃ q, GhFixedHit (M:=M) T q x := by
  constructor
  · intro h
    have xt := ((gh_original_root_certificate_iff Z tr).mp h).choose
    obtain ⟨q,yes⟩ := (gh_native_root_iff_positive Z tr rud ow wt xt).mp h
    exact ⟨q.val,q.property,xt,yes⟩
  · rintro ⟨q,qt,xt,yes⟩
    exact (gh_native_root_iff_positive Z tr rud ow wt xt).mpr ⟨⟨q,qt⟩,yes⟩

#print axioms gh_root_tape_read
#print axioms gh_fixed_hit_exists
end UltimateL.Intro.RankMarker
