import RouteCActualRows
import RouteCActualZero
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.HODSeat.RouteB
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1800000 in
theorem clopen_fixed_anchor_map {w R f g z b Q U H F₀ : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (zero : ∀ k,¬M.mem k z) (zw : M.mem z w)
    (bw : M.mem b w) (fresh : ∀ d,Rd_entry_d z d f → d ≠ b)
    (qf : M.IsSetFunctionFromTo J Q w U) (zeroF : Rd_entry_d z F₀ Q)
    (mark : GhLiteralAnchors (M:=M) w R f g F₀)
    (typed : ∀ i F,Rd_entry_d i F Q → M.IsSetFunctionFromTo J F R U)
    (hread : ∀y,M.mem y H ↔ ∃i,M.mem i w ∧ AtG R Q i y) :
    ∃ E N,(∀ c,M.mem c E ↔ M.mem c R ∧ ∃ k,M.mem k w ∧ RouteEdgeRow Z w R f g z b Q k c) ∧
       M.IsSetFunctionFromTo J N R H ∧ M.IsSetSurjectiveOnto J N R H ∧ GhLiteralAnchors (M:=M) w R f g N ∧
       ∀ a a' c u v,GhCodePair w f g a a' c → Rd_entry_d a u N → Rd_entry_d a' v N →
         (M.mem c E ↔ M.mem u v) := by
  obtainₛ V,law := ⟪F ∈ U | ∃ i ∈ w,rd_entry0_sat_l(i,F,Q)⟫
  have qv := (fn0_of_function_l K qf).retarget_l (C:=V) (fun i F iF =>
    (law F).mpr ⟨qf.output_mem_of_pairMember iF,i,qf.input_mem_of_pairMember iF,iF⟩)
  obtain ⟨N,nf,no,val,na⟩ := assemble_anchor_map Z real real.1 zero zw bw idx fresh (fn0_function_l K qv) (U:=H) (by
    intro F fV
    obtain ⟨_,i,iw,iF⟩ := (law F).mp fV
    have f' := typed i F iF
    exact fn0_function_l K ((fn0_of_function_l K f').retarget_l (C:=H)
      (fun a y ay=>(hread y).mpr ⟨i,iw,F,iF,a,f'.input_mem_of_pairMember ay,ay⟩)))
    (fun y yh=>(hread y).mp yh) zeroF mark
  obtainₛ E,er := ⟪c ∈ R | ∃ k ∈ w,RouteEdgeRow(w,R,f,g,z,b,Q,k,c)⟫
  refine ⟨E,N,er,nf,no,na,?_⟩
  intro a d c u v cd au dv
  let ar := nf.input_mem_of_pairMember au
  let dr := nf.input_mem_of_pairMember dv
  let rf x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  constructor
  · intro ce
    obtain ⟨_,k,_,_,a',ar',d',dr',cd',u',v',vu,vv,uv⟩ := (er c).mp ce
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf a ar) (rf d dr) (rf a' ar') (rf d' dr') cd cd'
    obtain rfl := nf.1.2 a u u' au ((val a u').mpr ⟨ar,vu⟩)
    obtain rfl := nf.1.2 d v v' dv ((val d v').mpr ⟨dr,vv⟩)
    exact uv
  · intro uv
    obtain ⟨k,kw,zk⟩ := cd.1.2.1 z zw
    exact (er c).mpr ⟨(real.2 c).mpr (fn0_function_l K cd.1),k,kw,zk,a,ar,d,dr,cd,u,v,
      ((val a u).mp au).2,((val d v).mp dv).2,uv⟩

#print axioms clopen_fixed_anchor_map
end UltimateL.RouteA

