import ColumnHCTransport
import ColumnCheckAnchor
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {W M : Structure.{0}} (AC : W.Models ZFC) (Z : M.Models ZF)
local_alias "T" => ZFC.models_zf_l AC
local_alias "I" => kp_pair_l (ZF.modelsKP T)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include Z AC in
theorem actual_ccc_subset_table (e : FullMap W M)
    {w P L b : W.Domain} {H : M.Domain}
    (O : Cond_order_d W P L P) (hH : M.MemberSubset H (e.map P))
    (gen : Generic_d W P L P (fun p=>M.mem (e.map p) H)) (hb : M.mem (e.map b) H)
    (j : FullMap (extension_l W T P L P (fun p=>M.mem (e.map p) H)) M)
    (law : ∀ x,ActualQValue T e P L P H x (j.map x))
    (hw : W.IsOmega w) (ccc : Ccc_d W I w P L P)
    (hc : ∀ p,W.mem p P → HCActual (M:=W) w p)
    {u : (extension_l W T P L P (fun p=>M.mem (e.map p) H)).Domain}
    :
    ∃ F,HCActual (M:=W) w F ∧
      (∀ i r q,Rd_entry_d i r F → W.mem q r → W.mem q P) ∧ ∀ n,M.mem n (e.map w) →
      (M.mem n (j.map u) ↔ ∃ r q,Rd_entry_d n r (e.map F) ∧ M.mem q r ∧ M.mem q H) := by
  obtain ⟨tau,tn,tv⟩ := value_name_l u
  obtain ⟨F,D,ff,fHC,spec⟩ := nice_table_exists AC O (gen.proper b hb).1 ccc hw hc (tau:=tau)
  refine ⟨F,fHC,?_,?_⟩
  · intro i r q ir qr
    obtain ⟨ct,c,cs,sub,pred⟩ := spec i r ir
    exact (sub q qr).1
  intro n nw
  obtain ⟨i,iw,rfl⟩ := (e.full w n).mp nw
  obtain ⟨r,rD,ir⟩ := ff.2.2 i iw
  obtain ⟨c,cs,read⟩ := nice_row_generic T O gen (spec i r ir)
  obtain ⟨s,ss,sn,su⟩ := zf_check_l W T (gen.proper b hb).1 i
  have eq := su c cs
  subst s
  have cn : Name_d W P c := sn
  obtain ⟨v,cv⟩ := name_value_l (R:=L) (z:=P) (U:=fun p=>M.mem (e.map p) H) cn
  have ev := checked_name_matches_ground_anchor Z T e O hH gen hb j law cs cv
  have image : M.mem (e.map i) (j.map u) ↔ (extension_l W T P L P (fun p=>M.mem (e.map p) H)).mem v u := by rw [←ev]; exact j.mem
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP T)) Z.1
  refine image.trans ((qval_mem_forcing_l O T gen cv tv).symm.trans (read.trans ⟨?_,?_⟩))
  · rintro ⟨q,qr,qh⟩
    exact ⟨e.map r,e.map q,(ent i r F).mp ir,e.mem.mpr qr,qh⟩
  · rintro ⟨r',q,ir',qr',qh⟩
    obtain ⟨i',r'',ir'',ii,rr⟩ := (image_entries_l e.map e.full ff.1.1 _ _).mp ir'
    have ii' := e.inj ii
    subst i'
    have rr' := ff.1.2 i r'' r ir'' ir
    subst r''
    subst r'
    obtain ⟨q',q'r,rfl⟩ := (e.full r q).mp qr'
    exact ⟨q',q'r,qh⟩
#print axioms actual_ccc_subset_table
end UltimateL.RouteCol
