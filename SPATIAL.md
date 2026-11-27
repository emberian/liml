# Spatial encounters

`make spatial` starts a disposable release vat and registry and prints a loopback URL. At the latest cut, select event 11 and click **Admit platform 13**. The button publishes the new history root and runs an authorized clock resident. The release vat asks the registry about platform 13 and checks the returned evidence with the carried receipts for 11 and 12. Open the preceding **Witness requested** frame to inspect which case went over the wire. The final frame has the accepted destination theorem. The proposal is still waiting to regraft.

The live command uses the same native worker and Candle configuration as the transport example. Reopening the URL within a session reads the two vats as they stand. Restarting the server creates a fresh session. The server accepts one named action at the current journal revision. A stale view can be refreshed before retrying. Only the owner can admit the resulting evidence and settle the write.

## Inspect a parked image

```sh
python3 examples/spatial_view.py parked/10.sqlite --branch 1 --output atlas.html
python3 examples/spatial_view.py parked/10.sqlite --allow 11,12 --output platforms.html
```

The exporter reads one SQLite snapshot. For a fork, the first view comes from the exact journal prefix cited by its parent link. Parent-scoped proof marks clear when the child starts. Each frame projects events admitted to the owner's stored cut, the sealed edges between them, the clock ranks, and the most recent displayed witness operation. A changed clock can move two events onto the same leaf while their chart positions stay fixed. Picking a group member outlines visible members of its rank class. An event's site and base time remain visible alongside its current rank. A custom planar map can be supplied with `--layout layout.json`, for example `{"11":[-60,20],"12":[90,40],"13":[100,-70]}`. The default spiral assigns presentation coordinates in history order. Neither assigns a physical position in the vat.

In a checked frame, **Destination** is the digest of the accepted theorem at the displayed cut. **Premise** is the replayed source theorem supplying that event's row in the destination derivation. A reappearing event can cite a receipt from before its disappearance. The standalone page displays these references. Replaying the proof takes the certificate and claim in the parked image and the Candle checker.

## Save the encounter

Click an event or use the focus selector. Drag to pan, scroll around a point to zoom, or use the arrow keys while the canvas has focus. **Fit** brings the entire exported cut into view. **Save viewport** creates a standalone HTML file containing one displayed cut, the events whose projected centers lie inside the rectangular viewport, and only edges with both endpoints in it. Opening that file restores its camera and visible focus. World, branch, cut metadata, coordinates and selected events' witness values and theorem digests travel with the file. The live session token and journal frames outside the selected cut are omitted. To limit what can reach the *initial* HTML, apply `--allow` when exporting from the owner.

This is a two-dimensional observation of one vat branch. The stored image and certificate are the separate artifacts for resuming execution. A browser selection becomes an action only through the explicit live handler.
