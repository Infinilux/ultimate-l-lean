import ColumnVpPrikryFrameExists
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.UBScaleSource YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/- Generic preservation over an actual whole stack of countable
ordinal bounds, indexed by the real finite stems. The local
ground parameter is the literal ordered pair (O,s). Structural
forcing parameters and the generic branch name are ground OD.
The table B may encode arbitrary countable bounds and does NOT
need to be OD; no choice of local trees is imposed. -/
theorem prikry_generic_hod_stack {w F X U P L b o B I O : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (space : Fseq_space_d J w X F)
    (ult : Maximal_d (ℳ:=M) X U) (cc : Cc_d w X U)
    (order0 : Cond_order_d M P L P)
    (pc : ∀p,M.mem p P↔MathiasCondition Z w F X U p)
    (order : ∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (bp : M.mem b P) (oe : ∀x,¬M.mem x o) (of' : M.mem o F)
    (bf : M.IsSetFunctionFromTo J B F I)
    (bounds : ∀s α,Rd_entry_d s α B→M.IsOrdinal α∧
      ∃ E,M.IsSetFunctionFromTo J E w α∧M.IsSetSurjectiveOnto J E w α)
    (fo : Ob_d O F) (xo : Ob_d O X) (uo : Ob_d O U)
    (po : Ob_d O P) (lo : Ob_d O L) (bo : Ob_d O b) :
    ∃g T p₀,Name_d M P g∧PrikryStemName (M:=M) P b g∧Ob_d O g∧
      MathiasTree Z w F X U o T∧KPair_d M p₀ o T∧
      ∀ (G : M.Domain→Prop),(gen : Generic_d M P L P G)→G p₀→G b→
        ∀ (e : FullMap M (extension_l M Z P L P G)),
        (∀a s,Check_d M b a s→Qval_d M P L P G s (e.map a))→
        ∀ g' : Name_quot_l M P L P G,Qval_d M P L P G g g'→
        ∀p s C,G p→KPair_d M p s C→
        ∀α,Rd_entry_d s α B→∀O',KPair_d M O' O s→
        ∀ q,KPair_d (extension_l M Z P L P G) q (e.map O') g'→
        ∀ y,(extension_l M Z P L P G).MemberSubset y (e.map α)→
          Ob_d (M:=extension_l M Z P L P G) q y→
          ∃Y,M.MemberSubset Y α∧Hb_d O' Y∧e.map Y=y := by
  obtain ⟨g,ng,glaw,go⟩ := prikry_stem_name Z hw space pc bp po bo
  have build {s α O'} (sf : M.mem s F) (sa : Rd_entry_d s α B) (pair : KPair_d M O' O s) :=
    (show ∃V,PrikryCanonicalFrame Z w F X U P L b g s O' α V∧MathiasTree Z w F X U s V∧
      ∀p,KPair_d M p s V→
      ∀ (G : M.Domain→Prop),(gen : Generic_d M P L P G)→G p→G b→
        ∀ (e : FullMap M (extension_l M Z P L P G)),
        (∀a s,Check_d M b a s→Qval_d M P L P G s (e.map a))→
        ∀g' : Name_quot_l M P L P G,Qval_d M P L P G g g'→
        ∀q,KPair_d (extension_l M Z P L P G) q (e.map O') g'→
        ∀y,(extension_l M Z P L P G).MemberSubset y (e.map α)→
          Ob_d (M:=extension_l M Z P L P G) q y→
          ∃Y,M.MemberSubset Y α∧Hb_d O' Y∧e.map Y=y from by
      obtain ⟨oa,E,ef,eo⟩ := bounds s α sa
      obtain ⟨oo,so⟩ := ordered_pair_ob Z pair
      exact prikry_canonical_frame_exists Z hw dc space ult cc order0 sf pc order bp ef eo oa
        (ob_trans_l Z oo fo) (ob_trans_l Z oo xo) (ob_trans_l Z oo uo)
        (ob_trans_l Z oo po) (ob_trans_l Z oo lo) (ob_trans_l Z oo bo) (ob_trans_l Z oo go) so)
  obtainₛ W,pW := ⟪𝒫(F)⟫
  obtainₛ (point) A,af,ar := ⟪s∈F ↦ V∈W | ∃α O',rd_entry0_sat_l(s,α,B)∧kpair0_sat_l(O',O,s)∧
    PrikryCanonicalFrame(w,F,X,U,P,L,b,g,s,O',α,V)⟫ using J
  case value =>
    intro s sf
    obtain ⟨α,_,sa⟩ := bf.2.2 s sf
    obtain ⟨O',pair⟩ := J.total O s
    obtain ⟨V,frame,vt,_⟩ := build sf sa pair
    refine ⟨V,(pW V).mpr (fun t tv=>(vt.2.2.1 t tv).1),⟨α,O',sa,pair,frame⟩,?_⟩
    rintro V' ⟨α',O'',sa',pair',frame'⟩
    obtain rfl := bf.1.2 s α α' sa sa'
    obtain rfl := kpair_unique_l M Z.1 pair pair'
    exact prikry_canonical_frame_unique Z frame frame'
  have trees s V (sv : Rd_entry_d s V A) : MathiasTree Z w F X U s V := by
    obtain ⟨sf,α,O',sa,pair,frame⟩ := (ar s V).mp sv
    obtain ⟨V',frame',vt,_⟩ := build sf sa pair
    exact prikry_canonical_frame_unique Z frame' frame ▸ vt
  obtain ⟨T,master,mt⟩ := prikry_master_tree Z hw space ult cc oe of' af trees
  obtain ⟨p₀,pair₀⟩ := J.total o T
  refine ⟨g,T,p₀,ng,glaw,go,mt,pair₀,?_⟩
  intro G gen p0G bg e checks g' gv p s C pg ps α sa O' pair q qp y ys yo
  obtain ⟨s',C',ps',ct⟩ := (pc p).mp (gen.proper p pg).1
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ps ps'
  obtain ⟨V,_,sV⟩ := af.2.2 s ct.1
  obtain ⟨_,α',O'',sa',pair',frame⟩ := (ar s V).mp sV
  obtain rfl := bf.1.2 s α α' sa sa'
  obtain rfl := kpair_unique_l M Z.1 pair pair'
  obtain ⟨V',frame',_,pres⟩ := build ct.1 sa pair
  obtain rfl := prikry_canonical_frame_unique Z frame frame'
  obtain ⟨p',pv⟩ := J.total s V
  have p'G := prikry_master_generic_meets Z hw space order0 gen pc order master mt pair₀ p0G trees p s C pg ps V sV p' pv
  exact pres p' pv G gen p'G bg e checks g' gv q qp y ys yo

#print axioms prikry_generic_hod_stack
end UltimateL.RouteCol
