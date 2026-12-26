import UBRelativeSectionReaderImage
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong UltimateL.RouteOrdGame
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "K" => ZF.modelsKP Z
local_alias "K0" => ZF.modelsKP W
set_option maxHeartbeats 1700000

include Z W in
theorem section_reader_image {w R S E L H σ n F D V z h : N.Domain}
    (ords : ∀ a,M.IsOrdinal a→∃ i,e.map i=a)
    (real : Baire_d I w R) (lfn : N.IsSetFunctionFromTo I L w w)
    (hfn : N.IsSetFunctionFromTo I H w w) (zV : N.mem z V)
    (read : RelCanonicalRead W w R S E L H σ n F D V z h) :
    RelCanonicalRead Z (e.map w) (e.map R) (e.map S) (e.map E) (e.map L) (e.map H)
      (e.map σ) (e.map n) (e.map F) (e.map D) (e.map V) (e.map z) (e.map h) := by
  let resp := fun d v : N.Domain=>RelResponseValue W w R S E L H σ n d v
  let resp' := fun d v : M.Domain=>RelResponseValue Z (e.map w) (e.map R) (e.map S)
    (e.map E) (e.map L) (e.map H) (e.map σ) (e.map n) d v
  have resp_eq (d v : N.Domain) : resp d v ↔ resp' (e.map d) (e.map v) :=
    section_response_image Z W e ords real lfn hfn
  let pre := fun d a v : N.Domain=>N.mem v V ∧ N.mem v a ∧ resp d v ∧
    ∀ b,N.mem b V→N.mem b a→resp d b→b=v
  let pre' := fun d a v : M.Domain=>M.mem v (e.map V) ∧ M.mem v a ∧ resp' d v ∧
    ∀ b,M.mem b (e.map V)→M.mem b a→resp' d b→b=v
  have pre_eq (d a v : N.Domain) : pre d a v ↔ pre' (e.map d) (e.map a) (e.map v) := by
    refine ⟨?_,?_⟩
    · rintro ⟨vV,va,rv,uniq⟩
      refine ⟨e.mem.mpr vV,e.mem.mpr va,(resp_eq _ _).mp rv,?_⟩
      intro b bV ba rb
      obtain ⟨c,cV,rfl⟩ := (e.full V b).mp bV
      exact congrArg e.map (uniq c cV (e.mem.mp ba) ((resp_eq _ _).mpr rb))
    · rintro ⟨vV,va,rv,uniq⟩
      exact ⟨e.mem.mp vV,e.mem.mp va,(resp_eq _ _).mpr rv,
        fun b bV ba rb=>e.inj (uniq (e.map b) (e.mem.mpr bV) (e.mem.mpr ba) ((resp_eq _ _).mp rb))⟩
  have ex_eq (d a : N.Domain) : (∃ v,pre d a v) ↔ ∃ v,pre' (e.map d) (e.map a) v := by
    constructor
    · rintro ⟨v,p⟩
      exact ⟨e.map v,(pre_eq ..).mp p⟩
    · rintro ⟨v,p⟩
      obtain ⟨u,uV,rfl⟩ := (e.full V v).mp p.1
      exact ⟨u,(pre_eq ..).mpr p⟩
  have hf := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full
    (fn0_function_l K0 read.1.1)
  have law (d : M.Domain) (dd : M.mem d (e.map D)) (a : M.Domain) (da : Rd_entry_d d a (e.map F)) (v : M.Domain) : Rd_entry_d d v (e.map h) ↔
      pre' d a v ∨ (v=e.map z ∧ ¬∃ u,pre' d a u) := by
    obtain ⟨d0,d0d,rfl⟩ := (e.full D d).mp dd
    obtain ⟨i,a0,id,eq,rfl⟩ := image_entry_pull_l K0 Z.1 e.map e.inj e.full da
    have ei : i=d0 := e.inj eq
    subst i
    by_cases vV : M.mem v (e.map V)
    · obtain ⟨v0,v0V,rfl⟩ := (e.full V v).mp vV
      exact (entry_image Z W e _ _ _).symm.trans ((read.2 d0 d0d a0 id v0).trans
        (or_congr (pre_eq ..) (and_congr ⟨congrArg e.map,fun eq=>e.inj eq⟩ (not_congr (ex_eq ..)))))
    · constructor
      · intro hv
        exact (vV (hf.output_mem_of_pairMember hv)).elim
      · intro hv
        exact hv.elim (fun p=>(vV p.1).elim) (fun p=>(vV (p.1.symm ▸ e.mem.mpr zV)).elim)
  have sec : RelSection (e.map D) (e.map F) (e.map V) (e.map h) := by
    refine ⟨fn0_of_function_l K hf,?_⟩
    intro d a v da dv
    obtain ⟨d0,v0,r,rfl,rfl⟩ := image_entry_pull_l K0 Z.1 e.map e.inj e.full dv
    obtain ⟨i,a0,id,eq,rfl⟩ := image_entry_pull_l K0 Z.1 e.map e.inj e.full da
    have ei : i=d0 := e.inj eq
    subst i
    exact e.mem.mpr (read.1.2 d0 a0 v0 id r)
  exact ⟨sec,law⟩

#print axioms section_reader_image
end UltimateL.HODSeat.RelativeDegree
