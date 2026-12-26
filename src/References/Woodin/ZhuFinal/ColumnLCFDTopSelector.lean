import ColumnLCFDCanonical

/-! A relative degree object in the current coding contains all LOWER reals,
not just its equivalence class. The selector is total on that real domain,
and hits the prescribed target exactly at every maximal-degree seed for
which the strategic response is guaranteed to win. -/
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.UBScaleSource
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem even_target_all {w R : M.Domain} (real : Baire_d I w R) :
    EvenTarget Z w R R R := by
  intro r
  constructor
  · intro rr
    obtain ⟨u,v,ur,vr,split⟩ := bool_split_decode Z real rr
    exact ⟨rr,u,ur,v,vr,split⟩
  · exact And.left

theorem canon_selector_total {w R T F V : M.Domain}
    (real : Baire_d I w R) (space : Fseq_space_d I w w T)
    (ff : M.IsSetFunctionFromTo I F R V)
    (rows : ∀ σ,M.mem σ V→M.IsSetFunctionFromTo I σ T w) :
    ∃G,M.IsSetFunctionFromTo I G R R ∧ CanonSelector Z w R T F G :=
  canon_selector_exists Z real space ff
    (fun _ σ ent=>⟨rows σ (ff.output_mem_of_pairMember ent),fun _ rr _=>rr⟩)
    (even_target_all Z real)

theorem canon_selector_hit {w R T F G V Q A y x : M.Domain}
    (real : Baire_d I w R)
    (_ff : M.IsSetFunctionFromTo I F R V)
    (graph : CanonSelector Z w R T F G)
    (a : EvenTarget Z w R Q A)
    (ent : Rd_entry_d y x G)
    (win : ∀ σ,Rd_entry_d y σ F→Gm_win_d I true w R T A σ) :
    M.mem x Q := by
  obtain ⟨τ,L,H,_,digits,g⟩ := graph
  obtain ⟨_,σ,r,ys,rr,left,_,read⟩ := (g.2 y x).mp ent
  have rA := (win σ ys).2 r rr left
  obtain ⟨_,z,zq,u,_,L',H',d',pr,_⟩ := (a r).mp rA
  obtain ⟨rfl,_⟩ := gh_digits_eq Z real.1 d' digits
  exact re_unique_l I Z.1 pr read ▸ zq

#print axioms canon_selector_total
#print axioms canon_selector_hit
end UltimateL.RouteCol.LCFD
