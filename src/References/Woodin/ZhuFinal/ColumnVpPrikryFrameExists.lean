import ColumnVpPrikryFrame
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.HODSeat.UBScaleSource YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem prikry_canonical_frame_exists {w F X U P L b g s α E O : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (space : Fseq_space_d J w X F)
    (ult : Maximal_d (ℳ:=M) X U) (cc : Cc_d w X U)
    (order0 : Cond_order_d M P L P) (sf : M.mem s F)
    (pc : ∀p,M.mem p P↔MathiasCondition Z w F X U p)
    (order : ∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (bp : M.mem b P)
    (ef : M.IsSetFunctionFromTo J E w α) (eo : M.IsSetSurjectiveOnto J E w α)
    (oa : M.IsOrdinal α) (of' : Ob_d O F) (ox : Ob_d O X) (ou : Ob_d O U)
    (op : Ob_d O P) (ol : Ob_d O L) (ob : Ob_d O b) (og : Ob_d O g) (os : Ob_d O s) :
    ∃ V,PrikryCanonicalFrame Z w F X U P L b g s O α V ∧ MathiasTree Z w F X U s V∧
      ∀ p,KPair_d M p s V→
      ∀ (G : M.Domain→Prop),(gen : Generic_d M P L P G)→G p→G b→
        ∀ (e : FullMap M (extension_l M Z P L P G)),
        (∀ a s,Check_d M b a s→Qval_d M P L P G s (e.map a))→
        ∀ g' : Name_quot_l M P L P G,Qval_d M P L P G g g'→
        ∀ q,KPair_d (extension_l M Z P L P G) q (e.map O) g'→
        ∀ y,(extension_l M Z P L P G).MemberSubset y (e.map α)→
          Ob_d (M:=extension_l M Z P L P G) q y→
          ∃ Y,M.MemberSubset Y α∧Hb_d O Y∧e.map Y=y := by
  obtain ⟨C,cr,ct⟩ := prikry_whole_tree_canonical Z hw space ult sf
  have oc := prikry_whole_tree_ob Z of' os cr
  obtain ⟨H,ho,hr⟩ := prikry_ground_cut_exists Z (O:=O) oa
  obtain ⟨a,ca,_,_⟩ := zf_check_l M Z bp O
  obtain ⟨v,cv,_,_⟩ := zf_check_l M Z bp α
  obtain ⟨h,ch,_,_⟩ := zf_check_l M Z bp H
  obtain ⟨τ,nt,law⟩ := prikry_formula_name_exists Z prikryOutsideFormula_closed (L:=L)
    (α:=α) (u:=a) (v:=g) (a:=v) (h:=h) bp
  have odτ := prikry_formula_name_od Z prikryOutsideFormula_closed op ol ob (ob_ordinal_l Z O oa)
    (check_is_ob Z ob (ob_parameter_l Z O) ca) og (check_is_ob Z ob (ob_ordinal_l Z O oa) cv)
    (check_is_ob Z ob ho ch) law
  obtain ⟨Y,yo,vote⟩ := prikry_pure_vote_od Z (ob_ordinal_l Z O (hw.isOrdinal K)) of' ox ou op ol ob odτ os oc (ob_ordinal_l Z O oa)
  obtain ⟨D,V,p,dr,vr,vt,vc,pv,dec⟩ := prikry_canonical_counted_vote Z hw dc space ult cc order0 ct pc order
    bp nt ef eo vote
  refine ⟨V,⟨C,H,a,v,h,τ,Y,D,cr,hr,ca,cv,ch,law,vote,dr,vr⟩,vt,?_⟩
  intro p' pv' G gen pg bg e checks g' gv q qp y ys od
  obtain rfl := kpair_unique_l M Z.1 pv pv'
  exact prikry_canonical_preservation_read Z order0 hr ca cv ch nt law yo oa dec gen pg bg e checks gv qp ys od

#print axioms prikry_canonical_frame_exists
end UltimateL.RouteCol
