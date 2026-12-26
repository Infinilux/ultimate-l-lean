import ColumnLCFDAtomReflection
import ColumnLCFDCoherentRestriction
import ColumnVpHODWeakCoding
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCCoherentGraph / lcCoherentGraph_m (w R A H F) in M using C,Z,I,Z.1 :=
  ⟪LCRelShape(F)∧∀r i,rd_entry0_sat_l(r,i,F)↔LCCoherentRead(w,R,A,H,r,i)⟫
set_predicate LCScopedCoding / lcScopedCoding_m (w R A H δ P a b t u F G U) in M using C,Z,I,Z.1 :=
  ⟪LCClockLeast(H,δ)∧LCCoherentGraph(w,R,A,H,F)∧
      VpPairNorm(w,R,δ,F,G)∧VpProgramChart(w,R,δ,G,P,a,b,t,u,U)⟫
set_predicate LCDecodedSubset / lcDecodedSubset_m (w R δ F G U a e S) in M using Z,I,Z.1 :=
  ⟪(∀i∈δ,GhMeets(R,G,U,e,i))∧∀i,i∈S↔i∈δ∧
    ∃r∈R,rd_entry0_sat_l(e,r,U)∧∃y∈R,GhSplit(w,r,y,a)∧rd_entry0_sat_l(y,i,F)⟫

theorem scoped_coding_exists {θ R P0 H len κ A w P a b t u:M.Domain}
    (ctx:CoherentContext C θ R P0 H len κ A) (real:Baire_d I w R):
    ∃F G U,LCScopedCoding C w R A H κ P a b t u F G U∧
      M.IsSetFunction I F∧(∀i,M.mem i κ→∃x,M.mem x R∧Rd_entry_d x i F)∧
      GhPrograms Z w R κ G P a b t u U:=by
  obtain ⟨F,D,ff,_,fs,fr⟩:=coherent_norm_graph C ctx real
  obtain ⟨G,gc⟩:=vp_pair_norm_exists Z w R κ F
  obtain ⟨U,chart,prog⟩:=vp_program_chart_exists Z w R κ G P a b t u
  exact ⟨F,G,U,⟨ctx.clock,⟨ff.1.1,fr⟩,gc,chart⟩,ff.1,
    fun i ii=>by obtain ⟨x,xd,xi⟩:=fs i ii;exact ⟨x,(coherent_read_bound C ctx ((fr x i).mp xi)).1,xi⟩,prog⟩

include C in
theorem scoped_coding_restrict {θ R P0 H len κ A w P a b t u F G U
    L i δ F' G' U':M.Domain}
    (ctx:CoherentContext C θ R P0 H len κ A)
    (ii:M.mem i len) (δθ:M.mem δ θ) (hr:M.IsRestrictionOf I L H i)
    (lo:LCScopedCoding C w R A L δ P a b t u F' G' U')
    (up:LCScopedCoding C w R A H κ P a b t u F G U):
    (∀x α,Rd_entry_d x α F'↔Rd_entry_d x α F∧M.mem α δ)∧
      (∀x α,Rd_entry_d x α G'↔Rd_entry_d x α G∧M.mem α δ)∧
      (∀x y,Rd_entry_d x y U'→Rd_entry_d x y U):=by
  have ff x α:Rd_entry_d x α F'↔Rd_entry_d x α F∧M.mem α δ:=
    (lo.2.1.2 x α).trans ((coherent_read_restrict C ctx ii δθ hr lo.1).trans
      (and_congr (up.2.1.2 x α).symm Iff.rfl))
  have below:M.MemberSubset δ κ:=by
    -- Every ordinal below the local least clock has an actual local norm name.
    -- Instead use intrinsic clock least and the fact every old endpoint is bounded by κ.
    have bnd:LCClockBound (M:=M) L κ:=by
      intro j e h x xe
      obtain ⟨t,b,U,jt,tr⟩:=h
      exact up.1.1 j e ⟨t,b,U,((hr.2 j t).mp jt).2,tr⟩ x xe
    rcases ctx.oθ.wellOrder.linear.compare δ δθ κ ctx.kθ with eq|dk|kd
    · exact fun _ h=>(Z.1.eq_of_same_members _ _ eq) ▸ h
    · exact (ctx.oθ.mem ctx.kθ).transitive δ dk
    · exact (lo.1.2 κ kd bnd).elim
  have gg x α:Rd_entry_d x α G'↔Rd_entry_d x α G∧M.mem α δ:=by
    constructor
    · intro h
      obtain ⟨xr,ad,y,yr,z,zr,spl,yi⟩:=(lo.2.2.1.2 x α).mp h
      exact ⟨(up.2.2.1.2 x α).mpr ⟨xr,below α ad,y,yr,z,zr,spl,((ff y α).mp yi).1⟩,ad⟩
    · rintro ⟨h,ad⟩
      obtain ⟨xr,ak,y,yr,z,zr,spl,yi⟩:=(up.2.2.1.2 x α).mp h
      exact (lo.2.2.1.2 x α).mpr ⟨xr,ad,y,yr,z,zr,spl,(ff y α).mpr ⟨yi,ad⟩⟩
  exact ⟨ff,gg,program_read_mono Z below (fun x α h=>((gg x α).mp h).1) lo.2.2.2 up.2.2.2⟩

#print axioms scoped_coding_exists
#print axioms scoped_coding_restrict
end UltimateL.RouteCol.LCFD
