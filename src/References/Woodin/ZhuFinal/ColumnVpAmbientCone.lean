import ColumnVpAmbientLower
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem vp_ambient_failure_set (ψ : UnarySchema 4) {S w R T D P : M.Domain} :
    ∃A,∀z,M.mem z A↔M.mem z R∧∃d,M.mem d D∧RelDegree R S z d∧∃p,Rd_entry_d d p P∧
      ψ.denote (⟨fun i=>[S,w,d,T].get i,fun _=>p⟩ : Env M 4) p := by
  let form : Formula 1 7 :=
      .existsE (.conj (.mem .newest (.bound 6))
        (.conj (relDegree_m (.bound 4) (.bound 2) (.bound 1) .newest)
          (.existsE (.conj (rd_entry0_m (.bound 1) .newest (.bound 8))
            (pred_m ψ (fun i=>[Term.bound 3,.bound 4,.bound 1,.bound 6].get i) .newest)))))
  have cl : form.FreeClosed := by
    simp only [form,Definitional.Formula.FreeClosed]
    refine ⟨⟨rfl,rfl⟩,relDegree_m_freeClosed _ _ _ _ rfl rfl rfl rfl,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,?_⟩
    exact pred_m_freeClosed ψ _ _ (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j=>j.elim0))))) rfl
  let φ : UnarySchema 6 := ⟨closedₛ[cl] form⟩
  let ρ : Env M 6 := ⟨fun i=>[S,w,R,T,D,P].get i,fun _=>P⟩
  obtain ⟨A,ar⟩ := ZF.separation_exists_d Z φ ρ R
  have read z : φ.denote ρ z↔∃d,M.mem d D∧RelDegree R S z d∧∃p,Rd_entry_d d p P∧
      ψ.denote (⟨fun i=>[S,w,d,T].get i,fun _=>p⟩ : Env M 4) p := by
    simp only [φ,form,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      relDegree_sat_l Z,rd_entry0_sat_l Z.1,pred_sat_l]
    apply exists_congr
    intro d
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply exists_congr
    intro p
    apply and_congr_right
    intro _
    apply Formula.closed_env_l _ ψ.code.closed
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j=>j.elim0))))) i
  exact ⟨A,fun z=>(ar z).trans (and_congr_right fun _=>read z)⟩

/-- Ambient OD challenges, local responding strategies. Unlike a
representative choice, the entire position table is degree-indexed.
This is the version used by the common-HOD Generation construction. -/
theorem vp_ambient_finite_strategic_cone {S w R T D P V : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (space : Fseq_space_d I w w T)
    (ds : RelDegreeSpace R S D) (pf : M.IsSetFunctionFromTo I P D V)
    (n : Nat) :
    ∃c,M.mem c R∧∀z,M.mem z R→RelLe S c z→∀d,RelDegree R S z d→
      ∀p,Rd_entry_d d p P→¬ (vp_ambient_failure_at n).denote
        (⟨fun i=>[S,w,d,T].get i,fun _=>p⟩ : Env M 4) p := by
  obtain ⟨A,ar⟩ := vp_ambient_failure_set Z (vp_ambient_failure_at n) (S:=S) (w:=w) (R:=R) (T:=T) (D:=D) (P:=P)
  have inv x y (xr : M.mem x R) (yr : M.mem y R) (xy : RelLe S x y) (yx : RelLe S y x) :
      M.mem x A↔M.mem y A := by
    have one (a b : M.Domain) (br : M.mem b R) (ab : RelLe S a b) (ba : RelLe S b a) :
      M.mem a A→M.mem b A := by
      intro aa
      obtain ⟨ar0,d,dD,deg,p,dp,fail⟩ := (ar a).mp aa
      obtain ⟨d',dg'⟩ := relative_degree Z R S b
      have eq := (relative_degree_eq Z ar0 br deg dg').mpr ⟨ab,ba⟩
      exact (ar b).mpr ⟨br,d,dD,eq.symm ▸ dg',p,dp,fail⟩
    exact ⟨one x y yr xy yx,one y x xr yx xy⟩
  obtain ⟨c,cr,side⟩ := relative_cone_dichotomy Z real ad (fun x h=>((ar x).mp h).1) inv
  rcases side with positive|negative
  · exfalso
    apply vp_ambient_no_finite_cone_failure Z real ad space ds n
    refine ⟨c,P,V,cr,pf,?_⟩
    intro z zr cz d deg p dp
    obtain ⟨_,d',d'D,deg',p',dp',fail⟩ := (ar z).mp (positive z zr cz)
    have eq := (relative_degree_eq Z zr zr deg deg').mpr ⟨rel_le_refl Z S z,rel_le_refl Z S z⟩
    subst d'
    obtain rfl := pf.1.2 d p p' dp dp'
    exact fail
  · refine ⟨c,cr,?_⟩
    intro z zr cz d deg p dp fail
    exact negative z zr cz ((ar z).mpr ⟨zr,d,(ds d).mpr ⟨z,zr,deg⟩,deg,p,dp,fail⟩)

#print axioms vp_ambient_finite_strategic_cone
end UltimateL.RouteCol

