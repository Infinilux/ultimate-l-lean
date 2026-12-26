import ColumnZhuRestrictionRead

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000

set_predicate ZhuGlobalDense / zhu_global_dense_m (P R D) in M satisfies zhu_global_dense_read :=
  ⟪∀ q∈P,∃ r∈P,rd_entry0_sat_l(r,q,R)∧r∈D⟫
theorem zhu_global_dense_delta {n} (P R D : Term n) :
    (zhu_global_dense_m P R D).IsDelta0 :=
  .forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..)))

set_predicate ZhuProjectedDense / zhu_projected_dense_m (C D n Q) in M satisfies zhu_projected_dense_read :=
  ⟪(∀ c∈Q,c∈C ∧ ∃ d∈D,ZhuRestriction(c,d,n)) ∧
    (∀ c∈C,(∃ d∈D,ZhuRestriction(c,d,n))→c∈Q)⟫
theorem zhu_projected_dense_delta {n} (C D a Q : Term n) :
    (zhu_projected_dense_m C D a Q).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem ..) (.existsMem _ (zhu_restriction_delta ..))))
    (.forallMem _ (.imp (.existsMem _ (zhu_restriction_delta ..)) (.mem ..)))

set_predicate ZhuDenseExtension / zhu_dense_extension_m (c D n d) in M satisfies zhu_dense_extension_read :=
  ⟪d∈D∧ZhuRestriction(c,d,n)⟫
theorem zhu_dense_extension_delta {n} (c D a d : Term n) :
    (zhu_dense_extension_m c D a d).IsDelta0 :=
  .conj (.mem ..) (zhu_restriction_delta ..)

variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- The actual dense projection is present in the collapsed hull,
and any accepted short condition can be extended to a named member
of the original full-product dense set. -/
theorem zhu_global_dense_projection
    (S : ZhuFiniteAdequateCapture CM w η C A Φ) (hw : M.IsOmega w)
    {P R P0 R0 n Cn Rn b C0 Rn0 H D0 : M.Domain}
    (prod : Fp_product_d Z w η P R)
    (nw : M.mem n w) (old : Fp_stage_d Z w η n Cn Rn b)
    (pe : Rd_entry_d P P0 S.F0) (re : Rd_entry_d R R0 S.F0)
    (ce : Rd_entry_d Cn C0 S.F0) (cr : Rd_entry_d Rn Rn0 S.F0)
    (prev : Gset_d C0 Rn0 C0 S.W0 H)
    (dW : M.mem D0 S.W0) (dsub : M.MemberSubset D0 P0)
    (dense : ZhuGlobalDense P0 R0 D0) :
    ∃ D d c c0 r, Rd_entry_d D D0 S.F0 ∧ M.mem d D ∧ M.mem d P ∧ M.mem d S.X ∧
      M.mem r w ∧ Fp_at_d I w η r d ∧ M.MemberSubset n r ∧
      M.mem c Cn ∧ Rd_entry_d c c0 S.F0 ∧ M.mem c0 H ∧ M.IsRestrictionOf I c d n := by
  have trH := ZF.h_transitive_l I Z S.hereditary
  let hn : Nonempty {x // M.mem x S.X} := ⟨⟨w,S.omegaIn⟩⟩
  obtain ⟨D,de⟩ := S.F0iso.onto D0 dW
  have nX := mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem nw
  obtain ⟨n0,_,ne⟩ := S.F0iso.function.2.1 n nX
  have nEq := zhu_ground_natural_fixed CM hw
    (fun x hx=>mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem hx) S.F0read nw ne
  subst n0
  have ds : M.MemberSubset D P := by
    let ρ : Env M 2 := ⟨fun i=>[D,P].get i,fun _=>D⟩
    let τ : Env M 2 := ⟨fun i=>[D0,P0].get i,fun _=>D0⟩
    have tr := zhu_ground_collapse_delta CM hw trH S.model S.sub S.elem S.W0tr S.F0iso
      (Formula.subset (.bound (0:Fin 2)) (.bound 1)) (by decide) (.atom ..) ρ τ
      (Fin.cases de (Fin.cases pe (fun i=>Fin.elim0 i))) hn
    exact (Formula.satisfies_subset_iff ρ (.bound (0:Fin 2)) (.bound 1)).mp
      (tr.mpr ((Formula.satisfies_subset_iff τ (.bound (0:Fin 2)) (.bound 1)).mpr dsub))
  have dg : ZhuGlobalDense P R D := by
    let ρ : Env M 3 := ⟨fun i=>[P,R,D].get i,fun _=>D⟩
    let τ : Env M 3 := ⟨fun i=>[P0,R0,D0].get i,fun _=>D0⟩
    have tr := zhu_ground_collapse_delta CM hw trH S.model S.sub S.elem S.W0tr S.F0iso
      (zhu_global_dense_m (.bound (0:Fin 3)) (.bound 1) (.bound 2))
      (by decide) (zhu_global_dense_delta ..) ρ τ (Fin.cases pe (Fin.cases re
        (Fin.cases de (fun i=>Fin.elim0 i)))) hn
    exact (zhu_global_dense_read Z.1 ρ ..).mp (tr.mpr ((zhu_global_dense_read Z.1 τ ..).mpr dense))
  obtainₛ U,ur := ⟪c∈Cn | ∃ d∈D,ZhuRestriction(c,d,n)⟫
  have uH := ZF.h_subsets_l I Z S.reg.isLimitOrdinal S.hereditary
    (S.sub.subset _ (S.F0iso.function.bound_l ce).1) U (fun x hx=>((ur x).mp hx).1)
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ zhu_projected_dense_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ zhu_projected_dense_delta .. }
  let ρ : Env M 3 := ⟨fun i=>[Cn,D,n].get i,fun _=>D⟩
  have read u : φ.denote ρ u↔ZhuProjectedDense Cn D n u := by
    change Formula.satisfies (ρ.push u) (zhu_projected_dense_m (.bound 1) (.bound 2) (.bound 3) .newest)↔_
    exact zhu_projected_dense_read Z.1 (ρ.push u) (.bound 1) (.bound 2) (.bound 3) .newest
  obtain ⟨Q,qX,qq⟩ := mh_delta_witness_l I Z hw trH S.model S.sub S.elem φ ρ
    (Fin.cases (S.F0iso.function.bound_l ce).1 (Fin.cases (S.F0iso.function.bound_l de).1
      (Fin.cases nX (fun i=>Fin.elim0 i)))) uH
    ((read U).mpr ⟨fun c h=>(ur c).mp h,fun c cc ex=>(ur c).mpr ⟨cc,ex⟩⟩)
  have qread := (read Q).mp qq
  obtain ⟨Q0,qW,qe⟩ := S.F0iso.function.2.1 Q qX
  have denseQ : ZhuGlobalDense Cn Rn Q := by
    intro p hp
    have pf := (old.stage.conditions p).mp hp
    have pP := (prod.conditions p).mpr ⟨n,nw,pf⟩
    obtain ⟨d,dP,dp,dD⟩ := dg p pP
    obtain ⟨r,rw,df⟩ := (prod.conditions d).mp dP
    have dl := ((prod.order d p).mp dp).2.2
    have nr := dl.domain_l I df pf
    obtain ⟨q,cut,qf⟩ := df.restrict_l Z nr
    have qc := (old.stage.conditions q).mpr qf
    have ql : Fp_le_d I q p := by
      intro i s is
      obtain ⟨t,it,st⟩ := dl i s is
      exact ⟨t,(cut.2 i t).mpr ⟨(pf.domain i).mpr ⟨s,is⟩,it⟩,st⟩
    exact ⟨q,qc,(old.stage.order q p).mpr ⟨qc,hp,ql⟩,
      qread.2 q qc ⟨d,dD,(zhu_restriction_iff Z df.function.1).mpr cut⟩⟩
  have dense0 : ZhuGlobalDense C0 Rn0 Q0 := by
    let ξ : Env M 3 := ⟨fun i=>[Cn,Rn,Q].get i,fun _=>D⟩
    let ζ : Env M 3 := ⟨fun i=>[C0,Rn0,Q0].get i,fun _=>D0⟩
    have tr := zhu_ground_collapse_delta CM hw trH S.model S.sub S.elem S.W0tr S.F0iso
      (zhu_global_dense_m (.bound (0:Fin 3)) (.bound 1) (.bound 2)) (by decide)
      (zhu_global_dense_delta ..) ξ ζ (Fin.cases ce (Fin.cases cr (Fin.cases qe
        (fun i=>Fin.elim0 i)))) hn
    exact (zhu_global_dense_read Z.1 ζ ..).mp (tr.mp ((zhu_global_dense_read Z.1 ξ ..).mpr denseQ))
  obtain ⟨p,pH⟩ := prev.inhabited
  obtain ⟨c0,cH,cQ⟩ := prev.meets p pH Q0 qW (fun q hq=>by
    obtain ⟨r,rb,rq,rQ⟩ := dense0 q hq.1
    exact ⟨r,⟨rb,fun h=>KP.mem_irrefl_d (ZF.modelsKP Z) C0 (h ▸ rb),rq⟩,rQ⟩)
  obtain ⟨c,ce'⟩ := S.F0iso.onto c0 (S.W0tr C0 (S.F0iso.function.bound_l ce).2 c0 (prev.proper c0 cH).1)
  have cq := (S.F0iso.member c Q c0 Q0 ce' qe).mpr cQ
  obtain ⟨cc,d,dd,cd⟩ := qread.1 c cq
  let ψ : Delta0UnarySchema 3 := {
    code := closedₛ zhu_dense_extension_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ zhu_dense_extension_delta .. }
  let σ : Env M 3 := ⟨fun i=>[c,D,n].get i,fun _=>D⟩
  have rd d : ψ.denote σ d↔M.mem d D∧ZhuRestriction c d n := by
    change Formula.satisfies (σ.push d) (zhu_dense_extension_m (.bound 1) (.bound 2) (.bound 3) .newest)↔_
    exact zhu_dense_extension_read Z.1 (σ.push d) (.bound 1) (.bound 2) (.bound 3) .newest
  obtain ⟨a,aX,ad⟩ := mh_delta_witness_l I Z hw trH S.model S.sub S.elem ψ σ
    (Fin.cases (S.F0iso.function.bound_l ce').1 (Fin.cases (S.F0iso.function.bound_l de).1
      (Fin.cases nX (fun i=>Fin.elim0 i))))
    (trH D (S.sub.subset _ (S.F0iso.function.bound_l de).1) d dd) ((rd d).mpr ⟨dd,cd⟩)
  have ad' := (rd a).mp ad
  have aP := ds a ad'.1
  obtain ⟨r,rw,af⟩ := (prod.conditions a).mp aP
  have cut := (zhu_restriction_iff Z af.function.1).mp ad'.2
  have nr := (show Fp_le_d I a c from fun i s h=>⟨s,((cut.2 i s).mp h).2,fun _ h=>h⟩).domain_l I af
    ((old.stage.conditions c).mp cc)
  exact ⟨D,a,c,c0,r,de,ad'.1,aP,aX,rw,af,nr,cc,ce',cH,cut⟩
#print axioms zhu_global_dense_projection
end UltimateL.RouteCol
