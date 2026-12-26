import ColumnVpHODCodingChart
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge
open UltimateL.Intro.RankMarker UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem local_program_chart_canonical {S w R x d q p : M.Domain}
    (real : Baire_d I w R) (ord : ∀a,M.mem a S→M.IsOrdinal a)
    (xr : M.mem x R) (deg : RelDegree R S x d) (pair : KPair_d M q S x)
    (so : Ob_d p S) (do' : Ob_d p d)
    (v B θ F : (hb_model_l Z q).Domain)
    (dd : B.val=d)
    (br : Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (to' : Ob_d p θ.val) (fo : Ob_d p F.val) :
    let H := hb_model_l Z q
    let W := hb_model_zf_l Z q
    ∃P a b t u U : H.Domain,GhResponses (M:=H) v B P∧GhTags (M:=H) B a b t u∧
      VpProgramChart W v B θ F P a b t u U∧GhPrograms W v B θ F P a b t u U∧
      Ob_d p P.val∧Ob_d p a.val∧Ob_d p b.val∧Ob_d p t.val∧Ob_d p u.val∧Ob_d p U.val := by
  intro H W
  obtain ⟨base,valid,wo,t0o,u0o,v0o,e0o,d0o⟩ := vp_hod_arithmetic_basis Z (p:=p) br
  have eqv : base.w=v := valid.reals.1.eq_l W.1 br.1
  obtain ⟨P,chart,resp⟩ := vp_response_chart_exists W valid
  let φP : UnarySchema 7 := ⟨closedₛ vpResponseChart_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) .newest⟩
  let ηP : Env H 7 := ⟨fun i=>[base.w,B,base.T,base.U,base.V,base.E,base.d].get i,fun _=>P⟩
  have po : Ob_d p P.val := by
    refine vp_hod_unique_od Z real ord xr deg pair so do' φP ηP ?_ P ?_
    · exact Fin.cases wo (Fin.cases (dd.symm ▸ do') (Fin.cases t0o (Fin.cases u0o (Fin.cases v0o
        (Fin.cases e0o (Fin.cases d0o (fun i=>i.elim0)))))))
    · intro P'
      have read : φP.denote ηP P'↔VpResponseChart base.w B base.T base.U base.V base.E base.d P' := by
        exact vpResponseChart_sat_l W (ηP.push P') (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest
      exact read.trans ⟨fun h=>vp_response_chart_unique W h chart,fun eq=>eq.symm ▸ chart⟩
  obtain ⟨a,b,t,u,tags,ao,bo,tco,uo⟩ := vp_hod_tags_od Z (p:=p) br
  have resp' : GhResponses (M:=H) v B P := eqv ▸ resp
  obtain ⟨U,uc,prog⟩ := vp_program_chart_exists W v B θ F P a b t u
  let φU : UnarySchema 9 := ⟨closedₛ vpProgramChart_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) .newest⟩
  let ηU : Env H 9 := ⟨fun i=>[v,B,θ,F,P,a,b,t,u].get i,fun _=>U⟩
  have Uo : Ob_d p U.val := by
    refine vp_hod_unique_od Z real ord xr deg pair so do' φU ηU ?_ U ?_
    · exact Fin.cases (show Ob_d p v.val from eqv ▸ wo) (Fin.cases (dd.symm ▸ do') (Fin.cases to' (Fin.cases fo (Fin.cases po
        (Fin.cases ao (Fin.cases bo (Fin.cases tco (Fin.cases uo (fun i=>i.elim0)))))))))
    · intro U'
      have read : φU.denote ηU U'↔VpProgramChart W v B θ F P a b t u U' := by
        simp only [φU,schema_eval,vpProgramChart_sat_l W]; rfl
      exact read.trans ⟨fun h=>vp_program_chart_unique W h uc,fun eq=>eq.symm ▸ uc⟩
  exact ⟨P,a,b,t,u,U,resp',tags,uc,prog,po,ao,bo,tco,uo,Uo⟩

#print axioms local_program_chart_canonical
end UltimateL.RouteCol.LCFD

